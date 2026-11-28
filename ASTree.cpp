#include <algorithm>
#include <cstring>
#include <cstdint>
#include <optional>
#include <stdexcept>
#include <string_view>
#include <unordered_set>
#include "ASTree.h"
#include "FastStack.h"
#include "pyc_numeric.h"
#include "bytecode.h"

// This must be a triple quote (''' or """), to handle interpolated string literals containing the opposite quote style.
// E.g. f'''{"interpolated "123' literal"}'''    -> valid.
// E.g. f"""{"interpolated "123' literal"}"""    -> valid.
// E.g. f'{"interpolated "123' literal"}'        -> invalid, unescaped quotes in literal.
// E.g. f'{"interpolated \"123\' literal"}'      -> invalid, f-string expression does not allow backslash.
// NOTE: Nested f-strings not supported.
#define F_STRING_QUOTE "'''"

static void append_to_chain_store(const PycRef<ASTNode>& chainStore,
        PycRef<ASTNode> item, FastStack& stack, const PycRef<ASTBlock>& curblock);

/* Use this to determine if an error occurred (and therefore, if we should
 * avoid cleaning the output tree) */
static bool cleanBuild;

/* Use this to prevent printing return keywords and newlines in lambdas. */
static bool inLambda = false;
static bool inPython2Generator = false;

/* Use this to keep track of whether we need to print out any docstring and
 * the list of global variables that we are using (such as inside a function). */
static bool printDocstringAndGlobals = false;

/* Use this to keep track of whether we need to print a class or module docstring */
static bool printClassDocstring = true;
static std::string_view private_class_name;
static bool preserve_offset_gaps = false;

// shortcut for all top/pop calls
static PycRef<ASTNode> StackPopTop(FastStack& stack)
{
    const auto node(stack.top());
    stack.pop();
    return node;
}

/* compiler generates very, VERY similar byte code for if/else statement block and if-expression
 *  statement
 *      if a: b = 1
 *      else: b = 2
 *  expression:
 *      b = 1 if a else 2
 *  (see for instance https://stackoverflow.com/a/52202007)
 *  here, try to guess if just finished else statement is part of if-expression (ternary operator)
 *  if it is, remove statements from the block and put a ternary node on top of stack
 */
static void CheckIfExpr(FastStack& stack, PycRef<ASTBlock> curblock, const PycModule* mod)
{
    if (stack.get_size() < 2)
        return;
    if (curblock->nodes().size() < 2)
        return;
    auto rit = curblock->nodes().crbegin();
    // the last is "else" block, the one before should be "if" (could be "for", ...)
    if ((*rit)->type() != ASTNode::NODE_BLOCK ||
        (*rit).cast<ASTBlock>()->blktype() != ASTBlock::BLK_ELSE)
        return;
    const auto alternate = (*rit).cast<ASTBlock>();
    ++rit;
    if ((*rit)->type() != ASTNode::NODE_BLOCK ||
        (*rit).cast<ASTBlock>()->blktype() != ASTBlock::BLK_IF)
        return;
    // Python 2.7 conditional expressions leave values on the stack.
    // The closing blocks of statement suites can have live enclosing
    // operands too, but must never be consumed as expressions.
    if (mod->verCompare(2, 7) == 0 && (alternate->size() != 0 || (*rit).cast<ASTBlock>()->size() != 0))
        return;
    auto else_expr = StackPopTop(stack);
    curblock->removeLast();
    auto if_block = curblock->nodes().back();
    auto if_expr = StackPopTop(stack);
    curblock->removeLast();
    stack.push(new ASTTernary(std::move(if_block), std::move(if_expr), std::move(else_expr)));
}

// Checked AST block operations: reconstruction failure selects the fallback.
static PycRef<ASTBlock>& nxscriptpp_checked_block_top(std::stack<PycRef<ASTBlock>>& frames)
{
    if (frames.empty())
        throw std::runtime_error("pycdc AST block stack is empty");
    return frames.top();
}
static void nxscriptpp_checked_block_pop(std::stack<PycRef<ASTBlock>>& frames)
{
    if (frames.empty())
        throw std::runtime_error("pycdc AST block stack underflow");
    frames.pop();
}

// Python 2.7 can thread a condition directly to a continue/forward jump's
// destination instead of the jump instruction at the start of the body.
static bool nxscriptpp_branch_reaches_body(PycBuffer source, PycModule* mod,
                                           int pos, int target)
{
    if (target == pos)
        return true;
    if (source.atEof())
        return false;
    int opcode, operand;
    bc_next(source, mod, opcode, operand, pos);
    return (opcode == Pyc::JUMP_ABSOLUTE_A && operand == target) ||
           (opcode == Pyc::JUMP_FORWARD_A && int64_t(pos) + operand == target);
}

static bool bind_store_target(PycModule* mod, const PycRef<ASTBlock>& block,
                              const PycRef<ASTNode>& value, const PycRef<ASTNode>& target)
{
    if (mod->verCompare(2, 7) != 0)
        return false;
    if (block->blktype() == ASTBlock::BLK_EXCEPT) {
        auto handler = block.cast<ASTCondBlock>();
        if (handler->expects_binding()) {
            handler->set_binding(target);
            return true;
        }
    }
    if (block->inited())
        return false;
    if (block->blktype() == ASTBlock::BLK_FOR) {
        block.cast<ASTIterBlock>()->setIndex(target);
        return true;
    }
    if (block->blktype() == ASTBlock::BLK_WITH) {
        const auto with = block.cast<ASTWithBlock>();
        with->setExpr(value);
        with->setVar(target);
        return true;
    }
    return false;
}

static PycRef<ASTNode> negate_test(PycRef<ASTNode> value, unsigned depth = 0)
{
    if (depth == 64)
        throw std::runtime_error("assertion condition nesting limit");
    if (value.type() == ASTNode::NODE_UNARY && value.cast<ASTUnary>()->op() == ASTUnary::UN_NOT)
        return value.cast<ASTUnary>()->operand();
    if (value.type() == ASTNode::NODE_BINARY) {
        const auto bin = value.cast<ASTBinary>();
        if (bin->op() == ASTBinary::BIN_LOG_AND || bin->op() == ASTBinary::BIN_LOG_OR)
            return new ASTBinary(negate_test(bin->left(), depth + 1), negate_test(bin->right(), depth + 1),
                bin->op() == ASTBinary::BIN_LOG_AND ? ASTBinary::BIN_LOG_OR : ASTBinary::BIN_LOG_AND);
    }
    return new ASTUnary(value, ASTUnary::UN_NOT);
}

static PycRef<ASTNode> read_parameter_target(const PycRef<PycCode>& code, PycModule* mod,
                                                PycBuffer& source, int& pos, unsigned depth)
{
    if (depth >= 64)
        throw std::runtime_error("tuple parameter nesting limit");
    int opcode, operand;
    bc_next(source, mod, opcode, operand, pos);
    if (opcode == Pyc::STORE_FAST_A)
        return new ASTName(code->getLocal(operand));
    if (opcode == Pyc::STORE_DEREF_A)
        return new ASTName(code->getCellVar(mod, operand));
    if (opcode != Pyc::UNPACK_SEQUENCE_A || operand <= 0 || operand > code->code()->length() - pos)
        throw std::runtime_error("invalid tuple parameter prologue");

    ASTTuple::value_t targets;
    targets.reserve(operand);
    for (int i = 0; i < operand; ++i)
        targets.push_back(read_parameter_target(code, mod, source, pos, depth + 1));
    return new ASTTuple(std::move(targets));
}

static std::vector<PycRef<ASTNode>> read_tuple_parameters(const PycRef<PycCode>& code, PycModule* mod,
                                                         PycBuffer& source, int& pos)
{
    std::vector<PycRef<ASTNode>> targets;
    if (mod->verCompare(2, 7) != 0)
        return targets;
    for (int i = 0; i < code->argCount(); ++i) {
        const auto name = code->getLocal(i);
        if (name->strValue().empty() || name->strValue().front() != '.')
            continue;
        if (name->strValue() != "." + std::to_string(i))
            throw std::runtime_error("invalid tuple parameter slot");
        int opcode, operand;
        bc_next(source, mod, opcode, operand, pos);
        if (opcode != Pyc::LOAD_FAST_A || operand != i)
            throw std::runtime_error("missing tuple parameter load");
        const auto target = read_parameter_target(code, mod, source, pos, 0);
        if (target.type() != ASTNode::NODE_TUPLE)
            throw std::runtime_error("missing tuple parameter unpack");
        if (targets.empty())
            targets.resize(code->argCount());
        targets[i] = target;
    }
    return targets;
}

static std::vector<PycRef<ASTNode>> read_tuple_parameters(const PycRef<PycCode>& code, PycModule* mod)
{
    PycBuffer source(code->code()->value(), code->code()->length());
    int pos = 0;
    return read_tuple_parameters(code, mod, source, pos);
}

struct TestedTerm {
    int start;
    int end;
    int taken;
    bool taken_when_true;
};

struct TestOperation {
    enum Kind { VALUE, NEGATED_VALUE, AND, OR } kind;
    size_t term = 0;
};

struct TestedCondition {
    std::vector<TestedTerm> terms;
    std::vector<TestOperation> operations;
    std::vector<PycRef<ASTNode>> values;
    int failure = 0;
};

static std::vector<TestOperation> compose_test(const std::vector<TestedTerm>& terms,
                                               size_t first, size_t end, int success, int failure,
                                               unsigned& budget)
{
    if (!budget)
        return {};
    --budget;
    // Each subexpression must leave the region through its own true/false
    // exits. This rejects overlapping paths that cannot be factored.
    for (size_t i = first; i < end; ++i) {
        for (int target : {terms[i].end, terms[i].taken}) {
            if (target == success || target == failure)
                continue;
            const auto boundary = std::find_if(terms.begin() + i + 1, terms.begin() + end,
                [target](const TestedTerm& term) { return term.start == target; });
            if (boundary == terms.begin() + end)
                return {};
        }
    }
    if (end == first + 1) {
        const auto& term = terms[first];
        const int on_true = term.taken_when_true ? term.taken : term.end;
        const int on_false = term.taken_when_true ? term.end : term.taken;
        if (on_true == success && on_false == failure)
            return {{TestOperation::VALUE, first}};
        if (on_true == failure && on_false == success)
            return {{TestOperation::NEGATED_VALUE, first}};
        return {};
    }
    for (size_t split = first + 1; split < end; ++split) {
        const int next = terms[split].start;
        for (auto op : {TestOperation::AND, TestOperation::OR}) {
            auto prefix = compose_test(terms, first, split,
                op == TestOperation::AND ? next : success,
                op == TestOperation::AND ? failure : next, budget);
            if (prefix.empty())
                continue;
            auto tail = compose_test(terms, split, end, success, failure, budget);
            if (!tail.empty()) {
                prefix.insert(prefix.end(), tail.begin(), tail.end());
                prefix.push_back({op});
                return prefix;
            }
        }
    }
    return {};
}

static bool scan_value_opcode(int opcode, int arg, int& depth)
{
    const auto apply_stack_effect = [&](int consumed) {
        if (consumed < 0 || consumed > depth)
            return false;
        depth -= consumed - 1;
        return true;
    };
    switch (opcode) {
    case Pyc::LOAD_NAME_A:
    case Pyc::LOAD_GLOBAL_A:
    case Pyc::LOAD_FAST_A:
    case Pyc::LOAD_DEREF_A:
    case Pyc::LOAD_CONST_A:
        ++depth;
        return true;
    case Pyc::LOAD_ATTR_A:
    case Pyc::UNARY_NOT:
    case Pyc::UNARY_NEGATIVE:
    case Pyc::UNARY_POSITIVE:
    case Pyc::UNARY_INVERT:
    case Pyc::UNARY_CONVERT:
    case Pyc::SLICE_0:
        return depth >= 1;
    case Pyc::COMPARE_OP_A:
    case Pyc::BINARY_SUBSCR:
    case Pyc::BINARY_ADD:
    case Pyc::BINARY_SUBTRACT:
    case Pyc::BINARY_MULTIPLY:
    case Pyc::BINARY_DIVIDE:
    case Pyc::BINARY_TRUE_DIVIDE:
    case Pyc::BINARY_FLOOR_DIVIDE:
    case Pyc::BINARY_MODULO:
    case Pyc::BINARY_POWER:
    case Pyc::BINARY_AND:
    case Pyc::BINARY_OR:
    case Pyc::BINARY_XOR:
    case Pyc::BINARY_LSHIFT:
    case Pyc::BINARY_RSHIFT:
    case Pyc::SLICE_1:
    case Pyc::SLICE_2:
        return apply_stack_effect(2);
    case Pyc::SLICE_3:
    case Pyc::STORE_MAP:
        return apply_stack_effect(3);
    case Pyc::BUILD_LIST_A:
    case Pyc::BUILD_TUPLE_A:
    case Pyc::BUILD_SET_A:
    case Pyc::BUILD_SLICE_A:
        return apply_stack_effect(arg);
    case Pyc::BUILD_MAP_A:
        return apply_stack_effect(0);
    case Pyc::CALL_FUNCTION_A:
    case Pyc::CALL_FUNCTION_VAR_A:
    case Pyc::CALL_FUNCTION_KW_A:
    case Pyc::CALL_FUNCTION_VAR_KW_A: {
        const int extras = (opcode == Pyc::CALL_FUNCTION_VAR_KW_A) ? 2 :
            (opcode == Pyc::CALL_FUNCTION_A ? 0 : 1);
        const int consumed = 1 + (arg & 0xff) + 2 * (arg >> 8) + extras;
        return apply_stack_effect(consumed);
    }
    default:
        return false;
    }
}

static bool has_value_alternate(PycBuffer source, PycModule* mod, int pos, int alternate, int limit)
{
    int depth = 0;
    for (int scanned = 0; scanned < 32 && pos < alternate && !source.atEof(); ++scanned) {
        int opcode, arg;
        bc_next(source, mod, opcode, arg, pos);
        if (scan_value_opcode(opcode, arg, depth))
            continue;
        if (pos != alternate || depth != 1)
            return false;
        if (opcode == Pyc::JUMP_FORWARD_A)
            return arg > 0 && int64_t(pos) + arg <= limit;
        return (opcode == Pyc::JUMP_IF_FALSE_OR_POP_A || opcode == Pyc::JUMP_IF_TRUE_OR_POP_A) &&
            arg > pos && arg <= limit;
    }
    return false;
}

static bool read_ternary_value(PycBuffer& source, PycModule* mod, int& pos, int alternate)
{
    if (alternate <= pos)
        return false;
    int depth = 0;
    for (int i = 0; i < 16 && pos < alternate && !source.atEof(); ++i) {
        int op, arg;
        bc_next(source, mod, op, arg, pos);
        if (op == Pyc::JUMP_FORWARD_A && pos == alternate && arg > 0 && depth == 1) {
            const auto join = int64_t(pos) + arg;
            depth = 0;
            for (int j = 0; j < 16 && pos < join && !source.atEof(); ++j) {
                bc_next(source, mod, op, arg, pos);
                if (!scan_value_opcode(op, arg, depth))
                    return false;
            }
            return pos == join && depth == 1;
        }
        if (!scan_value_opcode(op, arg, depth))
            break;
    }
    return false;
}

static bool read_next_test(PycBuffer& source, PycModule* mod, int& pos, TestedTerm& term)
{
    term.start = pos;
    int operands = 0;
    int comparison_cleanup = -1;
    for (int scanned = 0; scanned < 24 && !source.atEof(); ++scanned) {
        int opcode, arg;
        bc_next(source, mod, opcode, arg, pos);
        switch (opcode) {
        case Pyc::DUP_TOP: {
            if (operands < 2)
                return false;
            int rotate, compare, test, cleanup, unused;
            bc_next(source, mod, rotate, unused, pos);
            bc_next(source, mod, compare, arg, pos);
            if (rotate != Pyc::ROT_THREE || compare != Pyc::COMPARE_OP_A || arg >= ASTCompare::CMP_EXCEPTION)
                return false;
            bc_next(source, mod, test, cleanup, pos);
            if (test != Pyc::JUMP_IF_FALSE_OR_POP_A || cleanup <= pos ||
                (comparison_cleanup >= 0 && comparison_cleanup != cleanup))
                return false;
            comparison_cleanup = cleanup;
            --operands;
            break;
        }
        case Pyc::JUMP_FORWARD_A: {
            if (pos != comparison_cleanup || arg != 2)
                return false;
            int rotate, pop, unused;
            bc_next(source, mod, rotate, unused, pos);
            bc_next(source, mod, pop, unused, pos);
            if (rotate != Pyc::ROT_TWO || pop != Pyc::POP_TOP)
                return false;
            comparison_cleanup = -1;
            break;
        }
        case Pyc::POP_JUMP_IF_FALSE_A:
        case Pyc::POP_JUMP_IF_TRUE_A:
            // A value nested in a longer comparison has its own test.
            // Both value arms replace the condition with one operand.
            if (operands > 1 && comparison_cleanup < 0) {
                if (!read_ternary_value(source, mod, pos, arg))
                    return false;
                break;
            }
            term.end = pos;
            term.taken = arg;
            term.taken_when_true = opcode == Pyc::POP_JUMP_IF_TRUE_A;
            return operands == 1 && comparison_cleanup < 0 && term.taken != term.end;
        default:
            if (!scan_value_opcode(opcode, arg, operands))
                return false;
        }
    }
    return false;
}

static std::optional<int> forward_destination(const PycCode& code, PycModule* mod, int offset);
static bool is_conditional_suite(const PycRef<ASTBlock>& block);
static std::optional<int> loop_tail_join(const PycCode& code, PycModule* mod,
                                         const PycRef<ASTBlock>& block, int head, int alternate);
static bool threads_to_loop_head(const PycCode& code, PycModule* mod, int offset, int head);

static std::optional<TestedCondition> find_test_condition(const PycCode& code, PycBuffer source,
                                                          PycModule* mod, int pos, TestedTerm first, int limit,
                                                          const std::stack<PycRef<ASTBlock>>& blocks,
                                                          bool in_comprehension)
{
    TestedCondition condition;
    condition.terms.push_back(first);
    TestedTerm term{};
    std::optional<int> loop_head;
    PycRef<ASTBlock> loop;
    bool looked_for_loop = false;
    const auto find_owning_loop = [&] {
        if (looked_for_loop) return;
        looked_for_loop = true;
        for (auto enclosing = blocks; !enclosing.empty(); enclosing.pop()) {
            const auto owner = enclosing.top();
            if (owner->blktype() == ASTBlock::BLK_FOR) {
                loop = owner;
                loop_head = owner.cast<ASTIterBlock>()->start();
                return;
            }
            if (owner->blktype() == ASTBlock::BLK_WHILE) {
                loop = owner;
                loop_head = owner.cast<ASTCondBlock>()->get_loop_start();
                return;
            }
            if (!is_conditional_suite(owner) && owner->blktype() != ASTBlock::BLK_ELSE)
                return;
        }
    };
    bool looked_for_outer_exit = false;
    std::optional<int> outer_exit;
    std::optional<TestedCondition> prefix;
    unsigned composition_budget = 4096;
    while (condition.terms.size() < 16 && pos < limit && read_next_test(source, mod, pos, term)) {
        if (prefix && pos > prefix->failure)
            break;
        condition.terms.push_back(term);
        if (pos >= limit)
            continue;
        std::optional<std::vector<TestedTerm>> threaded;
        if (pos <= code.code()->length() - 3) {
            const auto following = Pyc::ByteToOpcode(2, 7, static_cast<unsigned char>(code.code()->value()[pos]));
            if (following == Pyc::JUMP_ABSOLUTE_A || following == Pyc::JUMP_FORWARD_A) {
                const auto success = forward_destination(code, mod, pos);
                if (success && *success != pos) {
                    // An empty true suite can jump immediately to the join.
                    // Earlier successful tests can bypass that jump.
                    threaded = condition.terms;
                    for (auto& term : *threaded) {
                        if (term.taken > pos && forward_destination(code, mod, term.taken) == success)
                            term.taken = pos;
                    }
                } else if (following == Pyc::JUMP_ABSOLUTE_A && !in_comprehension && condition.terms.size() >= 3) {
                    find_owning_loop();
                    if (loop_head && *loop_head < pos && threads_to_loop_head(code, mod, pos, *loop_head)) {
                        // The compiler may send earlier tests straight to a
                        // continue instead of entering its single-jump body.
                        threaded = condition.terms;
                        for (auto& term : *threaded)
                            if (term.taken == *loop_head)
                                term.taken = pos;
                    }
                }
            }
        }
        const auto& terms = threaded ? *threaded : condition.terms;
        bool joins_later_test = false;
        bool skips_to_body = false;
        std::optional<int> failure;
        for (size_t i = 0; i < terms.size(); ++i) {
            const int target = terms[i].taken;
            if (target == pos) {
                skips_to_body |= condition.terms[i].taken_when_true && i + 1 < condition.terms.size();
                continue;
            }
            const auto begin = terms.begin() + i + 1;
            const auto next = std::find_if(begin, terms.end(),
                [target](const TestedTerm& value) { return value.start == target; });
            if (next != terms.end()) {
                joins_later_test |= next != begin;
                continue;
            }
            if (target <= pos || target > limit)
                find_owning_loop();
            const bool skips_iteration = loop_head && target == *loop_head;
            if (!looked_for_outer_exit && target > limit && limit >= pos + 3 &&
                !in_comprehension && is_conditional_suite(blocks.top())) {
                looked_for_outer_exit = true;
                // A nested Boolean test can skip the enclosing alternate
                // via the enclosing guard's own forward separator.
                const auto exit = forward_destination(code, mod, limit - 3);
                const auto exhaustion = loop_head ? loop_tail_join(code, mod, loop, *loop_head, limit) : std::nullopt;
                const bool loop_separator = exhaustion && target < *exhaustion &&
                    threads_to_loop_head(code, mod, limit - 3, *loop_head) &&
                    threads_to_loop_head(code, mod, target, *loop_head);
                if ((exit && *exit > limit) || loop_separator) {
                    auto probe = source;
                    int at = pos, op, arg;
                    while (at < limit - 3)
                        bc_next(probe, mod, op, arg, at);
                    if (at == limit - 3)
                        outer_exit = loop_separator ? std::optional<int>(target) : exit;
                }
            }
            const bool valid_failure = skips_iteration || (!in_comprehension && target > pos &&
                (target <= limit || outer_exit == target ||
                 (outer_exit && forward_destination(code, mod, target) == outer_exit)));
            if (!valid_failure || (failure && target != *failure)) {
                failure.reset();
                break;
            }
            failure = target;
        }
        // Two tests with a direct success edge can still form one loop
        // predicate when the common failure edge is the loop backedge.
        const bool loop_failure = failure && loop_head && *failure == *loop_head;
        if (failure && (joins_later_test || skips_to_body) &&
            (condition.terms.size() >= 3 || loop_failure)) {
            condition.operations = compose_test(terms, 0, terms.size(), pos, *failure, composition_budget);
            if (!condition.operations.empty() && (joins_later_test || mod->prefer_structured_branch())) {
                condition.failure = *failure;
                if (prefix) {
                    if (pos == prefix->failure)
                        return condition;
                } else if (*failure > pos && condition.terms.back().taken_when_true) {
                    // A true edge may already go to the suite while the
                    // fallthrough evaluates the final term: (a and b) or c or d.
                    prefix = condition;
                } else {
                    return condition;
                }
            }
        }
    }
    return prefix;
}

static PycRef<ASTNode> build_test_expression(const TestedCondition& condition)
{
    std::vector<PycRef<ASTNode>> result;
    for (const auto& operation : condition.operations) {
        if (operation.kind == TestOperation::VALUE) {
            result.push_back(condition.values[operation.term]);
        } else if (operation.kind == TestOperation::NEGATED_VALUE) {
            result.push_back(new ASTUnary(condition.values[operation.term], ASTUnary::UN_NOT));
        } else {
            auto right = result.back();
            result.pop_back();
            const auto op = operation.kind == TestOperation::AND ? ASTBinary::BIN_LOG_AND : ASTBinary::BIN_LOG_OR;
            result.back() = new ASTBinary(result.back(), right, op);
        }
    }
    return result.back();
}

static bool is_conditional_suite(const PycRef<ASTBlock>& block)
{
    return block->blktype() == ASTBlock::BLK_IF || block->blktype() == ASTBlock::BLK_ELIF;
}

static std::optional<int> loop_tail_join(const PycCode& code, PycModule* mod,
                                         const PycRef<ASTBlock>& block, int head, int alternate)
{
    const auto bytes = code.code();
    int64_t exhausted;
    if (block->blktype() == ASTBlock::BLK_WHILE) {
        const auto loop = block.cast<ASTCondBlock>();
        if (loop->get_loop_start() != head)
            return {};
        exhausted = block->end();
        // SETUP_LOOP already established the aligned final backedge
        // of a constant-true loop, which has no POP_BLOCK.
        if (loop->is_unconditional_loop() && exhausted > int64_t(alternate) + 3)
            return static_cast<int>(exhausted);
    } else if (block->blktype() == ASTBlock::BLK_FOR) {
        const auto loop = block.cast<ASTIterBlock>();
        if (loop->isComprehension() || loop->start() != head)
            return {};
        PycBuffer iterator(bytes->value() + head, bytes->length() - head);
        int pos = head, opcode, arg;
        bc_next(iterator, mod, opcode, arg, pos);
        exhausted = int64_t(pos) + arg;
        if (opcode != Pyc::FOR_ITER_A || exhausted >= loop->end())
            return {};
    } else {
        return {};
    }
    if (exhausted <= int64_t(alternate) + 3 || exhausted >= bytes->length())
        return {};

    // Look at the fixed-width Python 2.7 tail only after checking its
    // opcodes. A false edge of a while can point into another suite,
    // whose bytes three positions earlier may not start an instruction.
    const auto* tail = reinterpret_cast<const unsigned char*>(bytes->value() + exhausted - 3);
    if (Pyc::ByteToOpcode(2, 7, tail[0]) != Pyc::JUMP_ABSOLUTE_A ||
        Pyc::ByteToOpcode(2, 7, tail[3]) != Pyc::POP_BLOCK ||
        (tail[1] | (int(tail[2]) << 8)) != head)
        return {};
    return static_cast<int>(exhausted);
}

// CPython 2.7 drops both the test and POP_BLOCK for a constant-true
// while. Its final backedge may precede the enclosing suite's separator.
static std::optional<int> unconditional_loop_end(const PycCode& code, PycModule* mod,
                                                 PycBuffer body, int head, int setup_exit,
                                                 const PycRef<ASTBlock>& owner)
{
    const auto bytes = code.code();
    const auto final_backedge = [&](int end) {
        if (end < int64_t(head) + 3 || end > bytes->length())
            return false;
        const auto* instruction = reinterpret_cast<const unsigned char*>(bytes->value() + end - 3);
        return Pyc::ByteToOpcode(2, 7, instruction[0]) == Pyc::JUMP_ABSOLUTE_A &&
            (instruction[1] | (int(instruction[2]) << 8)) == head;
    };
    int end = setup_exit;
    if (!final_backedge(end)) {
        const int alternate = owner->end();
        const bool statement_suite = is_conditional_suite(owner) ||
            (owner->blktype() == ASTBlock::BLK_ELSE && !owner->is_value_alternate());
        if (!statement_suite || alternate > setup_exit || alternate < 3 ||
            alternate > bytes->length() || !final_backedge(alternate - 3))
            return {};
        end = alternate - 3;
        const auto first = Pyc::ByteToOpcode(2, 7, static_cast<unsigned char>(bytes->value()[end]));
        if (first != Pyc::JUMP_FORWARD_A && first != Pyc::JUMP_ABSOLUTE_A)
            return {};
        PycBuffer separator(bytes->value() + end, 3);
        int at = end, op, arg;
        bc_next(separator, mod, op, arg, at);
        const int64_t exit = op == Pyc::JUMP_FORWARD_A ? int64_t(at) + arg : arg;
        const bool shares_loop_exit = op == Pyc::JUMP_ABSOLUTE_A && arg < head &&
            threads_to_loop_head(code, mod, setup_exit, arg);
        if (exit != setup_exit && !shares_loop_exit)
            return {};
    }

    // Confirm the suffix starts on a genuine instruction boundary.
    int at = head, op, arg;
    while (at < end - 3)
        bc_next(body, mod, op, arg, at);
    return at == end - 3 ? std::optional<int>(end) : std::nullopt;
}

static std::optional<int> forward_destination(const PycCode& code, PycModule* mod, int offset)
{
    const auto bytes = code.code();
    for (unsigned hops = 0; hops < 8; ++hops) {
        if (offset < 0 || offset > bytes->length())
            return {};
        if (offset == bytes->length())
            return offset;
        PycBuffer probe(bytes->value() + offset, bytes->length() - offset);
        int pos = offset, op, arg;
        bc_next(probe, mod, op, arg, pos);
        if (op != Pyc::JUMP_ABSOLUTE_A && op != Pyc::JUMP_FORWARD_A)
            return offset;
        const int64_t target = op == Pyc::JUMP_FORWARD_A ? int64_t(pos) + arg : arg;
        if (target <= offset || target > bytes->length())
            return {};
        offset = static_cast<int>(target);
    }
    return {};
}

// A terminal statement makes its remaining suite unreachable when there
// is no transfer into that byte range from outside the suite.
static bool is_unentered_region(const PycCode& code, PycModule* mod, int first, int end)
{
    const auto bytes = code.code();
    if (first < 0 || end <= first || end > bytes->length())
        return false;
    PycBuffer source(bytes->value(), bytes->length());
    bool aligned_end = end == bytes->length();
    for (int pos = 0; !source.atEof(); ) {
        const auto at = pos;
        int op, arg;
        bc_next(source, mod, op, arg, pos);
        aligned_end |= at == end;
        if (at >= first && at < end)
            continue;
        int64_t target;
        switch (op) {
        case Pyc::JUMP_ABSOLUTE_A:
        case Pyc::POP_JUMP_IF_FALSE_A:
        case Pyc::POP_JUMP_IF_TRUE_A:
        case Pyc::JUMP_IF_FALSE_OR_POP_A:
        case Pyc::JUMP_IF_TRUE_OR_POP_A:
        case Pyc::CONTINUE_LOOP_A:
            target = arg;
            break;
        case Pyc::FOR_ITER_A:
        case Pyc::JUMP_FORWARD_A:
        case Pyc::SETUP_LOOP_A:
        case Pyc::SETUP_EXCEPT_A:
        case Pyc::SETUP_FINALLY_A:
        case Pyc::SETUP_WITH_A:
            target = int64_t(pos) + arg;
            break;
        default:
            continue;
        }
        if (target >= first && target < end)
            return false;
    }
    return aligned_end;
}

static bool threads_to_loop_head(const PycCode& code, PycModule* mod, int offset, int head)
{
    const auto bytes = code.code();
    for (unsigned hops = 0; hops < 8; ++hops) {
        if (offset == head)
            return true;
        if (offset < 0 || offset > bytes->length() - 3)
            return false;
        const int first = Pyc::ByteToOpcode(2, 7, static_cast<unsigned char>(bytes->value()[offset]));
        if (first != Pyc::JUMP_ABSOLUTE_A && first != Pyc::JUMP_FORWARD_A)
            return false;
        PycBuffer probe(bytes->value() + offset, 3);
        int at = offset, op, arg;
        bc_next(probe, mod, op, arg, at);
        const auto next = op == Pyc::JUMP_FORWARD_A ? int64_t(at) + arg : arg;
        if (next == head)
            return true;
        if (next <= offset || next >= bytes->length())
            return false;
        offset = static_cast<int>(next);
    }
    return false;
}

static int literal_type(const PycRef<ASTNode>& node)
{
    const auto literal = node.try_cast<ASTObject>();
    return literal ? literal->object().type() : PycObject::TYPE_NULL;
}

static bool is_integer_literal(int type)
{
    return type == PycObject::TYPE_INT || type == PycObject::TYPE_INT64 ||
        type == PycObject::TYPE_LONG;
}

static bool is_numeric_literal(int type)
{
    return is_integer_literal(type) || type == PycObject::TYPE_FLOAT ||
        type == PycObject::TYPE_BINARY_FLOAT || type == PycObject::TYPE_COMPLEX ||
        type == PycObject::TYPE_BINARY_COMPLEX;
}

static bool is_foldable_literal_operation(ASTBinary::BinOp op, int left, int right)
{
    switch (op) {
    case ASTBinary::BIN_ADD:
    case ASTBinary::BIN_SUBTRACT:
    case ASTBinary::BIN_MULTIPLY:
        return is_numeric_literal(left) && is_numeric_literal(right);
    case ASTBinary::BIN_MODULO:
        return (left == PycObject::TYPE_STRING || left == PycObject::TYPE_INTERNED) &&
            is_integer_literal(right);
    case ASTBinary::BIN_LSHIFT:
    case ASTBinary::BIN_RSHIFT:
    case ASTBinary::BIN_AND:
    case ASTBinary::BIN_OR:
    case ASTBinary::BIN_XOR:
        return is_integer_literal(left) && is_integer_literal(right);
    default:
        return false;
    }
}

static bool needs_literal_control_flow(const ASTBinary& binary)
{
    const auto left = literal_type(binary.left());
    const auto right = literal_type(binary.right());
    if (!is_integer_literal(right))
        return false;
    switch (binary.op()) {
    case ASTBinary::BIN_LSHIFT:
    case ASTBinary::BIN_RSHIFT:
    case ASTBinary::BIN_POWER:
        return is_integer_literal(left);
    case ASTBinary::BIN_MODULO:
        return left == PycObject::TYPE_STRING || left == PycObject::TYPE_INTERNED;
    default:
        return false;
    }
}

static PycRef<ASTNode> build_code(PycRef<PycCode> code, PycModule* mod,
                                 PycRef<ASTNode> outer_iter = nullptr,
                                 bool hidden_comprehension = false,
                                 unsigned generator_depth = 0)
{
    if (generator_depth > 64)
        throw std::runtime_error("generator expression nesting limit exceeded");
    const bool generator_expression = hidden_comprehension && code->name()->isEqual("<genexpr>");
    const bool set_comprehension = hidden_comprehension && code->name()->isEqual("<setcomp>");
    const bool dict_comprehension = hidden_comprehension && code->name()->isEqual("<dictcomp>");
    PycRef<ASTComprehension> generator;
    unsigned outer_loads = 0;
    PycBuffer source(code->code()->value(), code->code()->length());

    FastStack stack((mod->majorVer() == 1) ? 20 : code->stackSize());
    stackhist_t stack_hist;

    std::stack<PycRef<ASTBlock> > blocks;
    PycRef<ASTBlock> defblock = new ASTBlock(ASTBlock::BLK_MAIN);
    defblock->init();
    PycRef<ASTBlock> curblock = defblock;
    blocks.push(defblock);

    int opcode, operand;
    int curpos = 0;
    int pos = 0;
    int exhausted_loop_separator = -1;
    int previous_test = -1;
    int line_cursor = 0;
    int line_offset = 0;
    int latest_line_start = -1;
    const auto line_start_at = [&](int current) {
        const auto lines = code->lnTable();
        if (!lines)
            return -1;
        const auto* table = reinterpret_cast<const unsigned char*>(lines->value());
        while (line_cursor + 1 < lines->length() && table[line_cursor] <= current - line_offset) {
            line_offset += table[line_cursor];
            if (table[line_cursor + 1] != 0)
                latest_line_start = line_offset;
            line_cursor += 2;
        }
        return latest_line_start;
    };
    if (!hidden_comprehension)
        read_tuple_parameters(code, mod, source, pos);
    const auto shares_parent_exit = [&](int start, int boundary, int target) {
        if (boundary < start + 3 || target <= boundary || target > code->code()->length())
            return false;
        const auto join = forward_destination(*code, mod, boundary - 3);
        if (!join || *join < boundary ||
            join != forward_destination(*code, mod, target))
            return false;
        auto probe = source;
        int at = start, next, arg;
        while (at < boundary - 3)
            bc_next(probe, mod, next, arg, at);
        return at == boundary - 3;
    };
    const auto close_threaded_suites = [&](int join_target) {
        const auto is_statement_suite = [&](const PycRef<ASTBlock>& suite) {
            return is_conditional_suite(suite) ||
                (suite->blktype() == ASTBlock::BLK_ELSE && !suite->is_value_alternate());
        };
        if (mod->verCompare(2, 7) != 0 || join_target <= pos || !is_statement_suite(curblock) ||
            curblock->end() == pos || blocks.size() <= 2 || stack_hist.empty() ||
            stack.get_size() != stack_hist.top().get_size())
            return;

        // Threaded tests inside one arm can jump directly to the enclosing
        // join. Its own delimiter precedes the alternate's first instruction.
        auto enclosing = blocks;
        const auto join = forward_destination(*code, mod, join_target);
        unsigned closed = 0;
        while (join && enclosing.size() > 1 && is_statement_suite(enclosing.top()) &&
               enclosing.top()->end() != pos &&
               forward_destination(*code, mod, enclosing.top()->end()) == join) {
            enclosing.pop();
            ++closed;
        }
        if (!closed || enclosing.size() <= 1 || !is_conditional_suite(enclosing.top()) ||
            enclosing.top()->end() != pos || stack_hist.size() <= closed)
            return;

        for (unsigned i = 0; i < closed; ++i) {
            const auto branch = curblock;
            blocks.pop();
            curblock = blocks.top();
            stack = stack_hist.top();
            stack_hist.pop();
            if (branch->blktype() != ASTBlock::BLK_ELSE || branch->size() != 0)
                curblock->append(branch.cast<ASTNode>());
        }
    };
    int unpack = 0;
    bool unoptimized_literal_operation = false;
    std::vector<int> unpack_parents;
    const PycModule::ScopeLayout scoped_layout(*mod, *code);
    bool else_pop = false;
    bool need_try = false;
    bool variable_annotations = false;
    struct ValueCondition {
        int end;
        int stack_base;
        PycRef<ASTNode> left;
        ASTBinary::BinOp operation;
        PycRef<ASTBlock> owner;
    };
    std::vector<ValueCondition> value_conditions;
    std::optional<TestedCondition> tested_condition;
    const auto finish_value_condition = [&] {
        const auto frame = value_conditions.back();
        value_conditions.pop_back();
        if (stack.get_size() != frame.stack_base + 1)
            throw std::runtime_error("invalid value condition stack");
        const auto right = StackPopTop(stack);
        stack.push(new ASTBinary(frame.left, right, frame.operation));
    };
    struct ComparisonChain {
        int cleanup;
        int base;
        PycRef<ASTCompare> comparison;
        PycRef<ASTNode> last;
    };
    std::vector<ComparisonChain> comparison_chains;
    struct ComprehensionAlternative {
        PycRef<ASTIterBlock> loop;
        int body;
        PycRef<ASTNode> left;
        PycRef<ASTNode> right;
        bool has_right = false;
        std::optional<PycRef<ASTNode>> right_disjunction;
    };
    std::vector<ComprehensionAlternative> comprehension_alternatives;
    struct FilterConjunction {
        PycRef<ASTIterBlock> loop;
        int end;
        int success;
        PycRef<ASTNode> left;
    };
    std::vector<FilterConjunction> filter_conjunctions;
    std::vector<PycExceptionTableEntry> exception_entries;
    size_t next_exception_entry = 0;

    const auto append_unpack_target = [&](PycRef<ASTNode> target) {
        do {
            const auto tuple = stack.top().cast<ASTTuple>();
            tuple->add(target);
            if (--unpack > 0)
                return;
            target = StackPopTop(stack);
            if (unpack_parents.empty())
                break;
            unpack = unpack_parents.back();
            unpack_parents.pop_back();
        } while (true);

        const auto value = StackPopTop(stack);
        if (bind_store_target(mod, curblock, value, target))
            return;
        if (curblock->blktype() == ASTBlock::BLK_FOR && !curblock->inited()) {
            target.cast<ASTTuple>()->setRequireParens(false);
            curblock.cast<ASTIterBlock>()->setIndex(target);
        } else if (value.type() == ASTNode::NODE_CHAINSTORE) {
            append_to_chain_store(value, target, stack, curblock);
        } else {
            curblock->append(new ASTStore(value, target));
        }
    };

    // The 2.7 peephole optimizer replaces a two- or three-item
    // BUILD_TUPLE/UNPACK_SEQUENCE assignment with stack rotations.
    const auto recover_rotated_assignment = [&](int count) {
        if (mod->verCompare(2, 7) != 0 || unpack != 0 || stack.get_size() < count)
            return false;
        auto probe = source;
        int after = pos, next, arg;
        if (count == 3) {
            if (probe.atEof())
                return false;
            bc_next(probe, mod, next, arg, after);
            if (next != Pyc::ROT_TWO)
                return false;
        }
        const auto assignments = probe;
        const int assignment_pos = after;

        int stores = 0, loaded = 0;
        for (int scanned = 0; scanned < 32 && stores < count && !probe.atEof(); ++scanned) {
            bc_next(probe, mod, next, arg, after);
            int target_operands = -1;
            switch (next) {
            case Pyc::STORE_FAST_A:
            case Pyc::STORE_NAME_A:
            case Pyc::STORE_GLOBAL_A:
            case Pyc::STORE_DEREF_A:
                target_operands = 0;
                break;
            case Pyc::STORE_ATTR_A:
            case Pyc::STORE_SLICE_0:
                target_operands = 1;
                break;
            case Pyc::STORE_SUBSCR:
            case Pyc::STORE_SLICE_1:
            case Pyc::STORE_SLICE_2:
                target_operands = 2;
                break;
            case Pyc::STORE_SLICE_3:
                target_operands = 3;
                break;
            default:
                if (!scan_value_opcode(next, arg, loaded))
                    return false;
                break;
            }
            if (target_operands >= 0) {
                if (loaded != target_operands)
                    return false;
                loaded = 0;
                ++stores;
            }
        }
        if (stores != count)
            return false;

        ASTTuple::value_t values;
        values.reserve(count);
        for (int i = count; i > 0; --i) {
            const auto value = stack.top(i);
            if (value.type() == ASTNode::NODE_CHAINSTORE)
                return false;
            values.push_back(value);
        }
        if (std::all_of(values.begin(), values.end(), [](const auto& value) {
                return is_integer_literal(literal_type(value));
            }) && mod->render_literal_control_flow()) {
            // A constant branch keeps the tuple from folding before the
            // optimizer can recover the original stack rotation.
            const auto literal = values.front();
            PycRef<ASTNode> one = new ASTObject(new PycInt(1));
            PycRef<ASTNode> guard = new ASTCondBlock(ASTBlock::BLK_IF, 0, one);
            values.front() = new ASTTernary(guard, literal, literal);
        }
        for (int i = 0; i < count; ++i)
            stack.pop();
        stack.push(new ASTTuple(std::move(values)));
        stack.push(new ASTTuple({}));
        unpack = count;
        source = assignments;
        pos = assignment_pos;
        return true;
    };

    if (mod->verCompare(3, 11) >= 0) {
        exception_entries = code->exceptionTableEntries();
    }

    const auto begins_bare_handler = [&](int offset) {
        if (mod->verCompare(2, 7) != 0 || offset < 0 || offset > code->code()->length() - 3)
            return false;
        const auto* entry = reinterpret_cast<const unsigned char*>(code->code()->value() + offset);
        return Pyc::ByteToOpcode(2, 7, entry[0]) == Pyc::POP_TOP &&
            entry[0] == entry[1] && entry[1] == entry[2];
    };
    const auto begins_handler = [&](int offset) {
        if (mod->verCompare(2, 7) != 0 || offset < 0 || offset >= code->code()->length())
            return false;
        const auto byte = static_cast<unsigned char>(code->code()->value()[offset]);
        // A typed mismatch edge reaches either another exception match,
        // a bare match, or END_FINALLY.
        return Pyc::ByteToOpcode(2, 7, byte) == Pyc::DUP_TOP || begins_bare_handler(offset);
    };
    const auto ends_handlers = [&](int offset) {
        return mod->verCompare(2, 7) == 0 && offset >= 0 && offset < code->code()->length() &&
            Pyc::ByteToOpcode(2, 7, static_cast<unsigned char>(code->code()->value()[offset])) == Pyc::END_FINALLY;
    };
    const auto open_handler = [&] {
        stack_hist.push(stack);
        curblock = new ASTCondBlock(ASTBlock::BLK_EXCEPT, 0, nullptr);
        curblock->init();
        blocks.push(curblock);
    };
    const auto handler_skips_else = [&](int64_t target) {
        if (!ends_handlers(pos) || target <= pos + 1 || target > code->code()->length())
            return false;
        auto enclosing = blocks;
        unsigned suites = 0;
        unsigned snapshots = 0;
        while (enclosing.size() > 2) {
            const auto suite = enclosing.top();
            const bool ends_at_handler_marker =
                suite->blktype() == ASTBlock::BLK_ELSE && suite->end() == pos + 1;
            if (suite->is_value_alternate() ||
                !(is_conditional_suite(suite) || suite->blktype() == ASTBlock::BLK_ELSE))
                break;
            enclosing.pop();
            const auto inner_try = enclosing.top().try_cast<ASTContainerBlock>();
            const bool completed_try_else = suite->blktype() == ASTBlock::BLK_ELSE && inner_try &&
                inner_try->hasExcept() && !inner_try->hasFinally() && inner_try->end() <= curpos;
            bool empty_else_alias = false;
            if (suite->blktype() == ASTBlock::BLK_ELSE && !suite->size() &&
                suite->end() > pos && suite->end() < target) {
                const auto exit = forward_destination(*code, mod, suite->end());
                empty_else_alias = exit && exit == forward_destination(*code, mod, static_cast<int>(target));
            }
            if (suite->end() != target && !ends_at_handler_marker &&
                !empty_else_alias && !(completed_try_else && suite->end() == curpos)) {
                enclosing.push(suite);
                break;
            }
            ++suites;
            ++snapshots;
            if (completed_try_else) {
                // A completed inner try/else and its enclosing handler can
                // share the jump that skips the outer else.
                enclosing.pop();
                ++suites;
            }
        }
        if (enclosing.size() < 2 || enclosing.top()->blktype() != ASTBlock::BLK_EXCEPT ||
            stack_hist.size() <= snapshots)
            return false;
        const auto handler = enclosing.top();
        enclosing.pop();
        const auto container = enclosing.top().try_cast<ASTContainerBlock>();
        if (!container || container->end() != pos + 1 ||
            (container->hasFinally() && target >= container->finally()))
            return false;
        // Finish source suites inside the handler before opening the else
        // reached by the normal try exit after END_FINALLY.
        for (unsigned i = 0; i < suites; ++i) {
            const auto suite = curblock;
            blocks.pop();
            if (suite->blktype() != ASTBlock::BLK_CONTAINER) {
                stack = stack_hist.top();
                stack_hist.pop();
            }
            curblock = blocks.top();
            if (suite->blktype() != ASTBlock::BLK_ELSE || suite->size() != 0)
                curblock->append(suite.cast<ASTNode>());
        }
        handler->setEnd(static_cast<int>(target));
        return true;
    };
    const auto zero_separator = [&](int from, int64_t target) {
        if (from < 0 || target != int64_t(from) + 3 || target > code->code()->length())
            return false;
        const auto* jump = reinterpret_cast<const unsigned char*>(code->code()->value() + from);
        return Pyc::ByteToOpcode(2, 7, jump[0]) == Pyc::JUMP_FORWARD_A && jump[1] == 0 && jump[2] == 0;
    };
    const auto finish_try_else_in_guard = [&](int64_t target) {
        if (mod->verCompare(2, 7) != 0 || curblock->blktype() != ASTBlock::BLK_ELSE ||
            curblock->is_value_alternate() || target < 0 || target > code->code()->length() ||
            (target == pos && curblock->end() != pos) || blocks.size() < 4 || stack_hist.size() < 2)
            return;
        auto enclosing = blocks;
        auto try_else = enclosing.top();
        enclosing.pop();
        auto container = enclosing.top().try_cast<ASTContainerBlock>();
        unsigned nested_alternates = 0;
        while (!container && target > pos && try_else->end() == target && enclosing.size() > 2 &&
               enclosing.top()->blktype() == ASTBlock::BLK_ELSE && !enclosing.top()->is_value_alternate()) {
            ++nested_alternates;
            try_else = enclosing.top();
            enclosing.pop();
            container = enclosing.top().try_cast<ASTContainerBlock>();
        }
        if (!container || !container->hasExcept() || container->hasFinally() ||
            stack_hist.size() <= nested_alternates + 1)
            return;
        enclosing.pop();
        const auto owner = enclosing.top();
        while (enclosing.size() > 1 && enclosing.top()->blktype() == ASTBlock::BLK_ELSE &&
               !enclosing.top()->is_value_alternate() && enclosing.top()->end() == target)
            enclosing.pop();
        const auto guard = enclosing.top();
        if (!is_conditional_suite(guard) || (guard->end() != pos &&
            !(try_else->end() == pos && guard->end() == target && zero_separator(pos, target))))
            return;

        if (target < pos) {
            // The try's else may close on a loop backedge also reached
            // through one of the handler's forward jump aliases.
            if (try_else->end() <= pos ||
                !threads_to_loop_head(*code, mod, try_else->end(), static_cast<int>(target)))
                return;
            while (enclosing.size() > 1 && is_conditional_suite(enclosing.top()))
                enclosing.pop();
            const auto loop = enclosing.top();
            if (!loop_tail_join(*code, mod, loop, static_cast<int>(target), pos))
                return;
        } else if (target != try_else->end()) {
            // The exception handler may exit through a jump over END_FINALLY.
            const auto handler_exit = forward_destination(*code, mod, try_else->end());
            if (!handler_exit || handler_exit != forward_destination(*code, mod, static_cast<int>(target)))
                return;
        }

        // The try's else ends at the separator of the outer if.
        // Attach the try first so the jump can open the outer alternate.
        for (; nested_alternates; --nested_alternates) {
            const auto child = curblock;
            blocks.pop();
            curblock = blocks.top();
            stack = stack_hist.top();
            stack_hist.pop();
            if (child->size())
                curblock->append(child.cast<ASTNode>());
        }
        container->append(try_else.cast<ASTNode>());
        blocks.pop();
        blocks.pop();
        stack = stack_hist.top();
        stack_hist.pop();
        curblock = owner;
        curblock->append(container.cast<ASTNode>());
    };
    while (!source.atEof()) {
#if defined(BLOCK_DEBUG) || defined(STACK_DEBUG)
        fprintf(stderr, "%-7d", pos);
    #ifdef STACK_DEBUG
        fprintf(stderr, "%-5d", (unsigned int)stack_hist.size() + 1);
    #endif
    #ifdef BLOCK_DEBUG
        for (unsigned int i = 0; i < blocks.size(); i++)
            fprintf(stderr, "    ");
        fprintf(stderr, "%s (%d)", curblock->type_str(), curblock->end());
    #endif
        fprintf(stderr, "\n");
#endif

        while (next_exception_entry < exception_entries.size()
                && exception_entries[next_exception_entry].start_offset < pos) {
            next_exception_entry++;
        }

        if (next_exception_entry < exception_entries.size()) {
            const auto& entry = exception_entries[next_exception_entry];
            if (entry.start_offset == pos
                    && entry.stack_depth == 0
                    && !entry.push_lasti) {
                if (curblock->blktype() == ASTBlock::BLK_CONTAINER) {
                    curblock.cast<ASTContainerBlock>()->setExcept(entry.target);
                } else {
                    PycRef<ASTBlock> next = new ASTContainerBlock(0, entry.target);
                    blocks.push(next.cast<ASTBlock>());
                    curblock = nxscriptpp_checked_block_top(blocks);
                }

                stack_hist.push(stack);
                PycRef<ASTBlock> tryblock = new ASTBlock(ASTBlock::BLK_TRY, entry.target, true);
                blocks.push(tryblock.cast<ASTBlock>());
                curblock = nxscriptpp_checked_block_top(blocks);
                next_exception_entry++;
            }
        }

        if (curblock->blktype() == ASTBlock::BLK_TRY
                && curblock->end() == pos
                && blocks.size() > 1) {
            PycRef<ASTBlock> prev = curblock;
            nxscriptpp_checked_block_pop(blocks);
            curblock = nxscriptpp_checked_block_top(blocks);

            if (curblock->blktype() == ASTBlock::BLK_CONTAINER
                    && curblock.cast<ASTContainerBlock>()->hasExcept()) {
                if (!stack_hist.empty()) {
                    stack = stack_hist.top();
                    stack_hist.pop();
                }

                curblock->append(prev.cast<ASTNode>());
                stack_hist.push(stack);

                PycRef<ASTBlock> except = new ASTCondBlock(ASTBlock::BLK_EXCEPT, 0, NULL, false);
                except->init();
                blocks.push(except);
                curblock = nxscriptpp_checked_block_top(blocks);
            } else {
                blocks.push(prev);
                curblock = prev;
            }
        }

        if (curblock->blktype() == ASTBlock::BLK_EXCEPT
                && curblock->end() == pos
                && blocks.size() > 1 && !ends_handlers(pos)) {
            PycRef<ASTBlock> prev = curblock;
            nxscriptpp_checked_block_pop(blocks);
            curblock = nxscriptpp_checked_block_top(blocks);

            if (!stack_hist.empty()) {
                stack = stack_hist.top();
                stack_hist.pop();
            }

            const auto loop_handler = curblock.try_cast<ASTContainerBlock>();
            if (prev->size() != 0 || (loop_handler && loop_handler->get_shared_exit() >= 0)) {
                curblock->append(prev.cast<ASTNode>());
            }

            const auto previous = prev.cast<ASTCondBlock>();
            if (loop_handler && previous->cond() && begins_handler(pos)) {
                open_handler();
            } else if (loop_handler && loop_handler->get_shared_exit() >= 0 && !source.atEof()) {
                auto probe = source;
                int after = pos, next, arg;
                bc_next(probe, mod, next, arg, after);
                if (next != Pyc::END_FINALLY) {
                    stack_hist.push(stack);
                    curblock = new ASTCondBlock(ASTBlock::BLK_EXCEPT, 0, nullptr);
                    curblock->init();
                    blocks.push(curblock);
                }
            }
            if (curblock->blktype() == ASTBlock::BLK_CONTAINER
                    && !curblock.cast<ASTContainerBlock>()->hasFinally()) {
                PycRef<ASTBlock> cont = curblock;
                nxscriptpp_checked_block_pop(blocks);
                curblock = nxscriptpp_checked_block_top(blocks);
                curblock->append(cont.cast<ASTNode>());
            }
        }

        if (curblock->blktype() == ASTBlock::BLK_CONTAINER && curblock->size() != 0 &&
            begins_handler(pos)) {
            // A return or raise already closed the typed handler, but
            // its unmatched exception edge starts another clause here.
            const auto previous = curblock->nodes().back().try_cast<ASTCondBlock>();
            if (previous && previous->blktype() == ASTBlock::BLK_EXCEPT &&
                previous->cond() && previous->end() == pos)
                open_handler();
        }

        curpos = pos;
        bc_next(source, mod, opcode, operand, pos);

        // An else-arm value is complete before the enclosing ternary joins.
        if (else_pop && curblock->blktype() == ASTBlock::BLK_ELSE) {
            while (!value_conditions.empty() && value_conditions.back().end == curpos &&
                   value_conditions.back().owner == curblock)
                finish_value_condition();
        }

        const bool tests_value = opcode == Pyc::JUMP_IF_FALSE_OR_POP_A ||
            opcode == Pyc::JUMP_IF_TRUE_OR_POP_A || opcode == Pyc::POP_JUMP_IF_FALSE_A ||
            opcode == Pyc::POP_JUMP_IF_TRUE_A;
        const bool value_else_join = mod->verCompare(2, 7) == 0 && tests_value && else_pop &&
            curblock->blktype() == ASTBlock::BLK_ELSE && curblock->size() == 0 &&
            curblock->inited() == ASTCondBlock::PRE_POPPED && !stack_hist.empty() &&
            stack_hist.top().get_size() > 0 && stack.get_size() == stack_hist.top().get_size() + 1;

        if (need_try && opcode != Pyc::SETUP_EXCEPT_A) {
            need_try = false;

            /* Store the current stack for the except/finally statement(s) */
            stack_hist.push(stack);
            PycRef<ASTBlock> tryblock = new ASTBlock(ASTBlock::BLK_TRY, curblock->end(), true);
            blocks.push(tryblock);
            curblock = nxscriptpp_checked_block_top(blocks);
        } else if (else_pop && (value_else_join ||
                (opcode != Pyc::JUMP_FORWARD_A
                && opcode != Pyc::JUMP_IF_FALSE_A
                && opcode != Pyc::JUMP_IF_FALSE_OR_POP_A
                && opcode != Pyc::POP_JUMP_IF_FALSE_A
                && opcode != Pyc::POP_JUMP_FORWARD_IF_FALSE_A
                && opcode != Pyc::JUMP_IF_TRUE_A
                && opcode != Pyc::JUMP_IF_TRUE_OR_POP_A
                && opcode != Pyc::POP_JUMP_IF_TRUE_A
                && opcode != Pyc::POP_JUMP_FORWARD_IF_TRUE_A
                && opcode != Pyc::POP_BLOCK))) {
            else_pop = false;

            PycRef<ASTBlock> prev = curblock;
            while (prev->end() < pos
                    && prev->blktype() != ASTBlock::BLK_MAIN) {
                if ((prev->blktype() == ASTBlock::BLK_IF || prev->blktype() == ASTBlock::BLK_ELIF) &&
                    prev.cast<ASTCondBlock>()->has_backward_test())
                    break;
                if (prev->blktype() != ASTBlock::BLK_CONTAINER) {
                    if (prev->end() == 0) {
                        break;
                    }

                    /* We want to keep the stack the same, but we need to pop
                     * a level off the history. */
                    //stack = stack_hist.top();
                    if (!stack_hist.empty())
                        stack_hist.pop();
                }
                nxscriptpp_checked_block_pop(blocks);

                if (blocks.empty())
                    break;

                curblock = nxscriptpp_checked_block_top(blocks);
                curblock->append(prev.cast<ASTNode>());

                prev = curblock;

                CheckIfExpr(stack, curblock, mod);
            }
        }

        // The join can follow a ternary; close its statement blocks first.
        while (!value_conditions.empty() && value_conditions.back().end == curpos)
            finish_value_condition();
        if (!value_conditions.empty() && value_conditions.back().end < curpos)
            throw std::runtime_error("missed value condition join");

        switch (opcode) {
        case Pyc::BINARY_OP_A:
            {
                ASTBinary::BinOp op = ASTBinary::from_binary_op(operand);
                if (op == ASTBinary::BIN_INVALID)
                    fprintf(stderr, "Unsupported `BINARY_OP` operand value: %d\n", operand);
                PycRef<ASTNode> right = stack.top();
                stack.pop();
                PycRef<ASTNode> left = stack.top();
                stack.pop();
                stack.push(new ASTBinary(left, right, op));
            }
            break;
        case Pyc::BINARY_ADD:
        case Pyc::BINARY_AND:
        case Pyc::BINARY_DIVIDE:
        case Pyc::BINARY_FLOOR_DIVIDE:
        case Pyc::BINARY_LSHIFT:
        case Pyc::BINARY_MODULO:
        case Pyc::BINARY_MULTIPLY:
        case Pyc::BINARY_OR:
        case Pyc::BINARY_POWER:
        case Pyc::BINARY_RSHIFT:
        case Pyc::BINARY_SUBTRACT:
        case Pyc::BINARY_TRUE_DIVIDE:
        case Pyc::BINARY_XOR:
        case Pyc::BINARY_MATRIX_MULTIPLY:
        case Pyc::INPLACE_ADD:
        case Pyc::INPLACE_AND:
        case Pyc::INPLACE_DIVIDE:
        case Pyc::INPLACE_FLOOR_DIVIDE:
        case Pyc::INPLACE_LSHIFT:
        case Pyc::INPLACE_MODULO:
        case Pyc::INPLACE_MULTIPLY:
        case Pyc::INPLACE_OR:
        case Pyc::INPLACE_POWER:
        case Pyc::INPLACE_RSHIFT:
        case Pyc::INPLACE_SUBTRACT:
        case Pyc::INPLACE_TRUE_DIVIDE:
        case Pyc::INPLACE_XOR:
        case Pyc::INPLACE_MATRIX_MULTIPLY:
            {
                ASTBinary::BinOp op = ASTBinary::from_opcode(opcode);
                if (op == ASTBinary::BIN_INVALID)
                    throw std::runtime_error("Unhandled opcode from ASTBinary::from_opcode");
                PycRef<ASTNode> right = stack.top();
                stack.pop();
                PycRef<ASTNode> left = stack.top();
                stack.pop();
                if (!unoptimized_literal_operation && mod->verCompare(2, 7) == 0 &&
                    is_foldable_literal_operation(op, literal_type(left), literal_type(right)))
                    unoptimized_literal_operation = true;
                stack.push(new ASTBinary(left, right, op));
            }
            break;
        case Pyc::BINARY_SUBSCR:
            {
                PycRef<ASTNode> subscr = stack.top();
                stack.pop();
                PycRef<ASTNode> src = stack.top();
                stack.pop();
                stack.push(new ASTSubscr(src, subscr));
            }
            break;
        case Pyc::BREAK_LOOP:
            curblock->append(new ASTKeyword(ASTKeyword::KW_BREAK));
            break;
        case Pyc::BUILD_CLASS:
            {
                PycRef<ASTNode> class_code = stack.top();
                stack.pop();
                PycRef<ASTNode> bases = stack.top();
                stack.pop();
                PycRef<ASTNode> name = stack.top();
                stack.pop();
                stack.push(new ASTClass(class_code, bases, name));
            }
            break;
        case Pyc::BUILD_FUNCTION:
            {
                PycRef<ASTNode> fun_code = stack.top();
                stack.pop();
                stack.push(new ASTFunction(fun_code, {}, {}));
            }
            break;
        case Pyc::BUILD_LIST_A:
            {
                ASTList::value_t values;
                for (int i=0; i<operand; i++) {
                    values.push_front(stack.top());
                    stack.pop();
                }
                stack.push(new ASTList(values));
            }
            break;
        case Pyc::BUILD_SET_A:
            {
                ASTSet::value_t values;
                for (int i=0; i<operand; i++) {
                    values.push_front(stack.top());
                    stack.pop();
                }
                stack.push(new ASTSet(values));
            }
            break;
        case Pyc::BUILD_MAP_A:
            if (mod->verCompare(3, 5) >= 0) {
                auto map = new ASTMap;
                for (int i=0; i<operand; ++i) {
                    PycRef<ASTNode> value = stack.top();
                    stack.pop();
                    PycRef<ASTNode> key = stack.top();
                    stack.pop();
                    map->add(key, value);
                }
                stack.push(map);
            } else {
                if (stack.top().type() == ASTNode::NODE_CHAINSTORE) {
                    stack.pop();
                }
                stack.push(new ASTMap());
            }
            break;
        case Pyc::BUILD_CONST_KEY_MAP_A:
            // Top of stack will be a tuple of keys.
            // Values will start at TOS - 1.
            {
                PycRef<ASTNode> keys = stack.top();
                stack.pop();

                ASTConstMap::values_t values;
                values.reserve(operand);
                for (int i = 0; i < operand; ++i) {
                    PycRef<ASTNode> value = stack.top();
                    stack.pop();
                    values.push_back(value);
                }

                stack.push(new ASTConstMap(keys, values));
            }
            break;
        case Pyc::STORE_MAP:
            {
                PycRef<ASTNode> key = stack.top();
                stack.pop();
                PycRef<ASTNode> value = stack.top();
                stack.pop();
                PycRef<ASTMap> map = stack.top().cast<ASTMap>();
                map->add(key, value);
            }
            break;
        case Pyc::BUILD_SLICE_A:
            {
                if (operand == 2) {
                    PycRef<ASTNode> end = stack.top();
                    stack.pop();
                    PycRef<ASTNode> start = stack.top();
                    stack.pop();

                    if (start.type() == ASTNode::NODE_OBJECT
                            && start.cast<ASTObject>()->object() == Pyc_None) {
                        start = NULL;
                    }

                    if (end.type() == ASTNode::NODE_OBJECT
                            && end.cast<ASTObject>()->object() == Pyc_None) {
                        end = NULL;
                    }

                    if (start == NULL && end == NULL) {
                        stack.push(new ASTSlice(ASTSlice::SLICE0));
                    } else if (start == NULL) {
                        stack.push(new ASTSlice(ASTSlice::SLICE2, start, end));
                    } else if (end == NULL) {
                        stack.push(new ASTSlice(ASTSlice::SLICE1, start, end));
                    } else {
                        stack.push(new ASTSlice(ASTSlice::SLICE3, start, end));
                    }
                } else if (operand == 3) {
                    PycRef<ASTNode> step = stack.top();
                    stack.pop();
                    PycRef<ASTNode> end = stack.top();
                    stack.pop();
                    PycRef<ASTNode> start = stack.top();
                    stack.pop();

                    if (start.type() == ASTNode::NODE_OBJECT
                            && start.cast<ASTObject>()->object() == Pyc_None) {
                        start = NULL;
                    }

                    if (end.type() == ASTNode::NODE_OBJECT
                            && end.cast<ASTObject>()->object() == Pyc_None) {
                        end = NULL;
                    }

                    if (step.type() == ASTNode::NODE_OBJECT
                            && step.cast<ASTObject>()->object() == Pyc_None) {
                        step = NULL;
                    }

                    /* We have to do this as a slice where one side is another slice */
                    /* [[a:b]:c] */

                    if (start == NULL && end == NULL) {
                        stack.push(new ASTSlice(ASTSlice::SLICE0));
                    } else if (start == NULL) {
                        stack.push(new ASTSlice(ASTSlice::SLICE2, start, end));
                    } else if (end == NULL) {
                        stack.push(new ASTSlice(ASTSlice::SLICE1, start, end));
                    } else {
                        stack.push(new ASTSlice(ASTSlice::SLICE3, start, end));
                    }

                    PycRef<ASTNode> lhs = stack.top();
                    stack.pop();

                    if (step == NULL) {
                        stack.push(new ASTSlice(ASTSlice::SLICE1, lhs, step));
                    } else {
                        stack.push(new ASTSlice(ASTSlice::SLICE3, lhs, step));
                    }
                }
            }
            break;
        case Pyc::BUILD_STRING_A:
            {
                // Nearly identical logic to BUILD_LIST
                ASTList::value_t values;
                for (int i = 0; i < operand; i++) {
                    values.push_front(stack.top());
                    stack.pop();
                }
                stack.push(new ASTJoinedStr(values));
            }
            break;
        case Pyc::BUILD_TUPLE_A:
            {
                // if class is a closure code, ignore this tuple
                PycRef<ASTNode> tos = stack.top();
                if (tos && tos->type() == ASTNode::NODE_LOADBUILDCLASS) {
                    break;
                }

                ASTTuple::value_t values;
                values.resize(operand);
                for (int i=0; i<operand; i++) {
                    values[operand-i-1] = stack.top();
                    stack.pop();
                }
                stack.push(new ASTTuple(values));
            }
            break;
        case Pyc::KW_NAMES_A:
            {

                int kwparams = code->getConst(operand).cast<PycTuple>()->size();
                ASTKwNamesMap kwparamList;
                std::vector<PycRef<PycObject>> keys = code->getConst(operand).cast<PycSimpleSequence>()->values();
                for (int i = 0; i < kwparams; i++) {
                    kwparamList.add(new ASTObject(keys[kwparams - i - 1]), stack.top());
                    stack.pop();
                }
                stack.push(new ASTKwNamesMap(kwparamList));
            }
            break;
        case Pyc::CALL_A:
        case Pyc::CALL_FUNCTION_A:
        case Pyc::INSTRUMENTED_CALL_A:
            {
                int kwparams = (operand & 0xFF00) >> 8;
                int pparams = (operand & 0xFF);
                ASTCall::kwparam_t kwparamList;
                ASTCall::pparam_t pparamList;

                /* Test for the load build class function */
                stack_hist.push(stack);
                int basecnt = 0;
                ASTTuple::value_t bases;
                bases.resize(basecnt);
                PycRef<ASTNode> TOS = stack.top();
                int TOS_type = TOS.type();
                // bases are NODE_NAME and NODE_BINARY at TOS
                while (TOS_type == ASTNode::NODE_NAME || TOS_type == ASTNode::NODE_BINARY) {
                    bases.resize(basecnt + 1);
                    bases[basecnt] = TOS;
                    basecnt++;
                    stack.pop();
                    TOS = stack.top();
                    TOS_type = TOS.type();
                }
                // qualified name is PycString at TOS
                PycRef<ASTNode> name = stack.top();
                stack.pop();
                PycRef<ASTNode> function = stack.top();
                stack.pop();
                PycRef<ASTNode> loadbuild = stack.top();
                stack.pop();
                int loadbuild_type = loadbuild.type();
                if (loadbuild_type == ASTNode::NODE_LOADBUILDCLASS) {
                    PycRef<ASTNode> call = new ASTCall(function, pparamList, kwparamList);
                    stack.push(new ASTClass(call, new ASTTuple(bases), name));
                    stack_hist.pop();
                    break;
                }
                else
                {
                    stack = stack_hist.top();
                    stack_hist.pop();
                }

                /*
                KW_NAMES(i)
                    Stores a reference to co_consts[consti] into an internal variable for use by CALL.
                    co_consts[consti] must be a tuple of strings.
                    New in version 3.11.
                */
                if (mod->verCompare(3, 11) >= 0) {
                    PycRef<ASTNode> object_or_map = stack.top();
                    if (object_or_map.type() == ASTNode::NODE_KW_NAMES_MAP) {
                        stack.pop();
                        PycRef<ASTKwNamesMap> kwparams_map = object_or_map.cast<ASTKwNamesMap>();
                        for (ASTKwNamesMap::map_t::const_iterator it = kwparams_map->values().begin(); it != kwparams_map->values().end(); it++) {
                            kwparamList.push_front(std::make_pair(it->first, it->second));
                            pparams -= 1;
                        }
                    }
                }
                else {
                    for (int i = 0; i < kwparams; i++) {
                        PycRef<ASTNode> val = stack.top();
                        stack.pop();
                        PycRef<ASTNode> key = stack.top();
                        stack.pop();
                        kwparamList.push_front(std::make_pair(key, val));
                    }
                }
                for (int i=0; i<pparams; i++) {
                    PycRef<ASTNode> param = stack.top();
                    stack.pop();
                    if (param.type() == ASTNode::NODE_FUNCTION) {
                        PycRef<ASTNode> fun_code = param.cast<ASTFunction>()->code();
                        PycRef<PycCode> code_src = fun_code.cast<ASTObject>()->object().cast<PycCode>();
                        PycRef<PycString> function_name = code_src->name();
                        if (function_name->isEqual("<lambda>") ||
                            (mod->verCompare(2, 7) == 0 && pparams == 1 && kwparamList.empty())) {
                            pparamList.push_front(param);
                        } else {
                            // Decorator used
                            PycRef<ASTNode> decor_name = new ASTName(function_name);
                            curblock->append(new ASTStore(param, decor_name));

                            pparamList.push_front(decor_name);
                        }
                    } else {
                        pparamList.push_front(param);
                    }
                }
                PycRef<ASTNode> func = stack.top();
                stack.pop();
                if ((opcode == Pyc::CALL_A || opcode == Pyc::INSTRUMENTED_CALL_A) &&
                        stack.top() == nullptr) {
                    stack.pop();
                }

                if (mod->majorVer() == 2 && mod->minorVer() == 7 &&
                    func.type() == ASTNode::NODE_FUNCTION) {
                    const auto child = func.cast<ASTFunction>()->code().cast<ASTObject>()->object().cast<PycCode>();
                    if (child->name()->isEqual("<genexpr>") || child->name()->isEqual("<setcomp>") ||
                        child->name()->isEqual("<dictcomp>")) {
                        if (pparamList.size() != 1 || !kwparamList.empty() ||
                            child->argCount() != 1 || !child->getLocal(0)->isEqual(".0") ||
                            !func.cast<ASTFunction>()->defargs().empty() ||
                            !func.cast<ASTFunction>()->kwdefargs().empty())
                            throw std::runtime_error("unsupported generator expression call");
                        stack.push(build_code(child, mod, pparamList.front(), true, generator_depth + 1));
                        break;
                    }
                }
                stack.push(new ASTCall(func, pparamList, kwparamList));
            }
            break;
        case Pyc::CALL_FUNCTION_VAR_A:
            {
                PycRef<ASTNode> var = stack.top();
                stack.pop();
                int kwparams = (operand & 0xFF00) >> 8;
                int pparams = (operand & 0xFF);
                ASTCall::kwparam_t kwparamList;
                ASTCall::pparam_t pparamList;
                for (int i=0; i<kwparams; i++) {
                    PycRef<ASTNode> val = stack.top();
                    stack.pop();
                    PycRef<ASTNode> key = stack.top();
                    stack.pop();
                    kwparamList.push_front(std::make_pair(key, val));
                }
                for (int i=0; i<pparams; i++) {
                    pparamList.push_front(stack.top());
                    stack.pop();
                }
                PycRef<ASTNode> func = stack.top();
                stack.pop();

                PycRef<ASTNode> call = new ASTCall(func, pparamList, kwparamList);
                call.cast<ASTCall>()->setVar(var);
                stack.push(call);
            }
            break;
        case Pyc::CALL_FUNCTION_KW_A:
            {
                PycRef<ASTNode> kw = stack.top();
                stack.pop();
                int kwparams = (operand & 0xFF00) >> 8;
                int pparams = (operand & 0xFF);
                ASTCall::kwparam_t kwparamList;
                ASTCall::pparam_t pparamList;
                for (int i=0; i<kwparams; i++) {
                    PycRef<ASTNode> val = stack.top();
                    stack.pop();
                    PycRef<ASTNode> key = stack.top();
                    stack.pop();
                    kwparamList.push_front(std::make_pair(key, val));
                }
                for (int i=0; i<pparams; i++) {
                    pparamList.push_front(stack.top());
                    stack.pop();
                }
                PycRef<ASTNode> func = stack.top();
                stack.pop();

                PycRef<ASTNode> call = new ASTCall(func, pparamList, kwparamList);
                call.cast<ASTCall>()->setKW(kw);
                stack.push(call);
            }
            break;
        case Pyc::CALL_FUNCTION_VAR_KW_A:
            {
                PycRef<ASTNode> kw = stack.top();
                stack.pop();
                PycRef<ASTNode> var = stack.top();
                stack.pop();
                int kwparams = (operand & 0xFF00) >> 8;
                int pparams = (operand & 0xFF);
                ASTCall::kwparam_t kwparamList;
                ASTCall::pparam_t pparamList;
                for (int i=0; i<kwparams; i++) {
                    PycRef<ASTNode> val = stack.top();
                    stack.pop();
                    PycRef<ASTNode> key = stack.top();
                    stack.pop();
                    kwparamList.push_front(std::make_pair(key, val));
                }
                for (int i=0; i<pparams; i++) {
                    pparamList.push_front(stack.top());
                    stack.pop();
                }
                PycRef<ASTNode> func = stack.top();
                stack.pop();

                PycRef<ASTNode> call = new ASTCall(func, pparamList, kwparamList);
                call.cast<ASTCall>()->setKW(kw);
                call.cast<ASTCall>()->setVar(var);
                stack.push(call);
            }
            break;
        case Pyc::CALL_METHOD_A:
            {
                ASTCall::pparam_t pparamList;
                for (int i = 0; i < operand; i++) {
                    PycRef<ASTNode> param = stack.top();
                    stack.pop();
                    if (param.type() == ASTNode::NODE_FUNCTION) {
                        PycRef<ASTNode> fun_code = param.cast<ASTFunction>()->code();
                        PycRef<PycCode> code_src = fun_code.cast<ASTObject>()->object().cast<PycCode>();
                        PycRef<PycString> function_name = code_src->name();
                        if (function_name->isEqual("<lambda>")) {
                            pparamList.push_front(param);
                        } else {
                            // Decorator used
                            PycRef<ASTNode> decor_name = new ASTName(function_name);
                            curblock->append(new ASTStore(param, decor_name));

                            pparamList.push_front(decor_name);
                        }
                    } else {
                        pparamList.push_front(param);
                    }
                }
                PycRef<ASTNode> func = stack.top();
                stack.pop();
                stack.push(new ASTCall(func, pparamList, ASTCall::kwparam_t()));
            }
            break;
        case Pyc::CONTINUE_LOOP_A:
            curblock->append(new ASTKeyword(ASTKeyword::KW_CONTINUE));
            break;
        case Pyc::COMPARE_OP_A:
            {
                PycRef<ASTNode> right = stack.top();
                stack.pop();
                PycRef<ASTNode> left = stack.top();
                stack.pop();
                if (!comparison_chains.empty()) {
                    const auto& chain = comparison_chains.back();
                    if (curpos < chain.cleanup && stack.get_size() == chain.base && left.isIdent(chain.last)) {
                        auto tail = source;
                        int at = pos, op, arg;
                        bc_next(tail, mod, op, arg, at);
                        const bool absolute_join = op == Pyc::JUMP_ABSOLUTE_A;
                        const int successful_target = arg;
                        if (at != chain.cleanup || (op != Pyc::JUMP_FORWARD_A && op != Pyc::RETURN_VALUE && !absolute_join))
                            throw std::runtime_error("unexpected comparison-chain continuation");
                        if (op == Pyc::JUMP_FORWARD_A && arg != 2)
                            throw std::runtime_error("unexpected comparison-chain join");
                        const bool returned = op == Pyc::RETURN_VALUE;
                        bc_next(tail, mod, op, arg, at);
                        if (op != Pyc::ROT_TWO)
                            throw std::runtime_error("missing comparison-chain rotation");
                        bc_next(tail, mod, op, arg, at);
                        if (op != Pyc::POP_TOP)
                            throw std::runtime_error("missing comparison-chain cleanup pop");
                        if (returned || absolute_join) {
                            auto lookahead = tail;
                            int next = at;
                            bc_next(lookahead, mod, op, arg, next);
                            if (returned && op != Pyc::RETURN_VALUE)
                                throw std::runtime_error("missing comparison-chain return");
                            if (absolute_join && (op != Pyc::JUMP_FORWARD_A ||
                                next != curblock->end() || next >= successful_target ||
                                int64_t(next) + arg != successful_target))
                                throw std::runtime_error("invalid threaded comparison-chain join");
                        }
                        chain.comparison->append_comparison(operand, right);
                        stack.push(chain.comparison.cast<ASTNode>());
                        comparison_chains.pop_back();
                        source = tail;
                        pos = at;
                        break;
                    }
                }
                auto arg = operand;
                if (mod->verCompare(3, 12) == 0)
                    arg >>= 4; // changed under GH-100923
                else if (mod->verCompare(3, 13) >= 0)
                    arg >>= 5;
                stack.push(new ASTCompare(left, right, arg));
            }
            break;
        case Pyc::CONTAINS_OP_A:
            {
                PycRef<ASTNode> right = stack.top();
                stack.pop();
                PycRef<ASTNode> left = stack.top();
                stack.pop();
                // The operand will be 0 for 'in' and 1 for 'not in'.
                stack.push(new ASTCompare(left, right, operand ? ASTCompare::CMP_NOT_IN : ASTCompare::CMP_IN));
            }
            break;
        case Pyc::DELETE_ATTR_A:
            {
                PycRef<ASTNode> name = stack.top();
                stack.pop();
                curblock->append(new ASTDelete(new ASTBinary(name, new ASTName(code->getName(operand)), ASTBinary::BIN_ATTR)));
            }
            break;
        case Pyc::DELETE_GLOBAL_A:
            code->markGlobal(code->getName(operand));
            /* Fall through */
        case Pyc::DELETE_NAME_A:
            {
                PycRef<PycString> varname = code->getName(operand);

                if (varname->length() >= 2 && varname->value()[0] == '_'
                        && varname->value()[1] == '[') {
                    /* Don't show deletes that are a result of list comps. */
                    break;
                }

                PycRef<ASTNode> name = new ASTName(varname);
                curblock->append(new ASTDelete(name));
            }
            break;
        case Pyc::DELETE_FAST_A:
            {
                PycRef<ASTNode> name;

                if (mod->verCompare(1, 3) < 0)
                    name = new ASTName(code->getName(operand));
                else
                    name = new ASTName(code->getLocal(operand));

                if (name.cast<ASTName>()->name()->value()[0] == '_'
                        && name.cast<ASTName>()->name()->value()[1] == '[') {
                    /* Don't show deletes that are a result of list comps. */
                    break;
                }

                curblock->append(new ASTDelete(name));
            }
            break;
        case Pyc::DELETE_SLICE_0:
            {
                PycRef<ASTNode> name = stack.top();
                stack.pop();

                curblock->append(new ASTDelete(new ASTSubscr(name, new ASTSlice(ASTSlice::SLICE0))));
            }
            break;
        case Pyc::DELETE_SLICE_1:
            {
                PycRef<ASTNode> upper = stack.top();
                stack.pop();
                PycRef<ASTNode> name = stack.top();
                stack.pop();

                curblock->append(new ASTDelete(new ASTSubscr(name, new ASTSlice(ASTSlice::SLICE1, upper))));
            }
            break;
        case Pyc::DELETE_SLICE_2:
            {
                PycRef<ASTNode> lower = stack.top();
                stack.pop();
                PycRef<ASTNode> name = stack.top();
                stack.pop();

                curblock->append(new ASTDelete(new ASTSubscr(name, new ASTSlice(ASTSlice::SLICE2, NULL, lower))));
            }
            break;
        case Pyc::DELETE_SLICE_3:
            {
                PycRef<ASTNode> lower = stack.top();
                stack.pop();
                PycRef<ASTNode> upper = stack.top();
                stack.pop();
                PycRef<ASTNode> name = stack.top();
                stack.pop();

                curblock->append(new ASTDelete(new ASTSubscr(name, new ASTSlice(ASTSlice::SLICE3, upper, lower))));
            }
            break;
        case Pyc::DELETE_SUBSCR:
            {
                PycRef<ASTNode> key = stack.top();
                stack.pop();
                PycRef<ASTNode> name = stack.top();
                stack.pop();

                curblock->append(new ASTDelete(new ASTSubscr(name, key)));
            }
            break;
        case Pyc::DUP_TOP:
            {
                // Augmented stores preserve the receiver of the load, not
                // an assignment-chain result. Keep the actual VM stack depth.
                if (mod->verCompare(2, 7) == 0 && !stack.empty() && !source.atEof()) {
                    auto lookahead = source;
                    int at = pos, rotate, compare, cmp, branch, cleanup, unused;
                    bc_next(lookahead, mod, rotate, unused, at);
                    if (rotate == Pyc::LOAD_ATTR_A || rotate == Pyc::SLICE_0) {
                        stack.push(stack.top());
                        break;
                    }
                    // A comparison keeps the shared middle operand once.
                    if (stack.get_size() >= 2 && rotate == Pyc::ROT_THREE && !lookahead.atEof()) {
                        bc_next(lookahead, mod, compare, cmp, at);
                        if (compare == Pyc::COMPARE_OP_A && cmp < ASTCompare::CMP_EXCEPTION && !lookahead.atEof()) {
                            bc_next(lookahead, mod, branch, cleanup, at);
                            if (branch == Pyc::JUMP_IF_FALSE_OR_POP_A && cleanup > at &&
                                cleanup <= code->code()->length() - 2) {
                                PycBuffer cleanup_code(code->code()->value() + cleanup, code->code()->length() - cleanup);
                                int cleanup_pos = cleanup, pop;
                                bc_next(cleanup_code, mod, rotate, unused, cleanup_pos);
                                if (rotate != Pyc::ROT_TWO || cleanup_code.atEof())
                                    throw std::runtime_error("unsupported duplicated comparison operand");
                                bc_next(cleanup_code, mod, pop, unused, cleanup_pos);
                                if (pop != Pyc::POP_TOP)
                                    throw std::runtime_error("unsupported comparison cleanup");
                                const auto right = StackPopTop(stack);
                                const auto left = StackPopTop(stack);
                                const auto base = stack.get_size();
                                if (!comparison_chains.empty() && comparison_chains.back().cleanup == cleanup) {
                                    auto& chain = comparison_chains.back();
                                    if (chain.base != base || !left.isIdent(chain.last))
                                        throw std::runtime_error("inconsistent comparison chain operands");
                                    chain.comparison->append_comparison(cmp, right);
                                    chain.last = right;
                                } else {
                                    comparison_chains.push_back({cleanup, base, new ASTCompare(left, right, cmp), right});
                                }
                                stack.push(right);
                                source = lookahead;
                                pos = at;
                                break;
                            }
                        }
                    }
                }
                bool duplicates_none_for_store = false;
                if (mod->verCompare(2, 7) == 0 && !stack.empty() && !stack.top()) {
                    auto probe = source;
                    int at = pos, depth = 0;
                    for (unsigned scanned = 0; scanned < 24 && !probe.atEof(); ++scanned) {
                        int next, arg;
                        bc_next(probe, mod, next, arg, at);
                        if (scan_value_opcode(next, arg, depth))
                            continue;
                        duplicates_none_for_store =
                            ((next == Pyc::STORE_FAST_A || next == Pyc::STORE_DEREF_A ||
                              next == Pyc::STORE_GLOBAL_A || next == Pyc::STORE_NAME_A ||
                              next == Pyc::UNPACK_SEQUENCE_A) && depth == 0) ||
                            (next == Pyc::STORE_ATTR_A && depth == 1) ||
                            (next == Pyc::STORE_SUBSCR && depth == 2) ||
                            (next == Pyc::STORE_SLICE_0 && depth == 1) ||
                            ((next == Pyc::STORE_SLICE_1 || next == Pyc::STORE_SLICE_2) && depth == 2) ||
                            (next == Pyc::STORE_SLICE_3 && depth == 3);
                        break;
                    }
                }
                if (stack.top().type() == PycObject::TYPE_NULL && !duplicates_none_for_store) {
                    stack.push(stack.top());
                } else if (stack.top().type() == ASTNode::NODE_CHAINSTORE) {
                    auto chainstore = stack.top();
                    stack.pop();
                    stack.push(stack.top());
                    stack.push(chainstore);
                } else {
                    // Track the base explicitly for None, which is also
                    // used as an empty AST stack slot.
                    const int base = duplicates_none_for_store ? stack.get_size() - 1 : -1;
                    stack.push(stack.top());
                    ASTNodeList::list_t targets;
                    stack.push(new ASTChainStore(targets, stack.top(), base));
                }
            }
            break;
        case Pyc::DUP_TOP_TWO:
            {
                PycRef<ASTNode> first = stack.top();
                stack.pop();
                PycRef<ASTNode> second = stack.top();

                stack.push(first);
                stack.push(second);
                stack.push(first);
            }
            break;
        case Pyc::DUP_TOPX_A:
            {
                std::stack<PycRef<ASTNode> > first;
                std::stack<PycRef<ASTNode> > second;

                for (int i = 0; i < operand; i++) {
                    PycRef<ASTNode> node = stack.top();
                    stack.pop();
                    first.push(node);
                    second.push(node);
                }

                while (first.size()) {
                    stack.push(first.top());
                    first.pop();
                }

                while (second.size()) {
                    stack.push(second.top());
                    second.pop();
                }
            }
            break;
        case Pyc::END_FINALLY:
            {
                const auto restore_snapshot = [&] {
                    if (stack_hist.empty())
                        throw std::runtime_error("missing exception stack snapshot at END_FINALLY");
                    stack = stack_hist.top();
                    stack_hist.pop();
                };
                const auto continue_protected_body = [&](const PycRef<ASTContainerBlock>& inner,
                                                         bool has_handler_snapshot = false) {
                    if (mod->verCompare(2, 7) != 0 || !inner || !inner->hasExcept() ||
                        !inner->hasFinally() || inner->end() != pos || inner->finally() <= pos ||
                        source.atEof())
                        return false;
                    auto probe = source;
                    int at = pos, next, arg;
                    bc_next(probe, mod, next, arg, at);
                    if (next == Pyc::POP_BLOCK)
                        return false;

                    // The inner try/except has completed, but normal code
                    // continues inside the outer try protected by finally.
                    if (has_handler_snapshot) {
                        restore_snapshot();
                    }
                    blocks.pop();
                    blocks.push(new ASTContainerBlock(inner->finally()));
                    curblock = new ASTBlock(ASTBlock::BLK_TRY, inner->finally(), true);
                    curblock->append(inner.cast<ASTNode>());
                    blocks.push(curblock);
                    stack_hist.push(stack);
                    return true;
                };
                bool isFinally = false;
                if (curblock->blktype() == ASTBlock::BLK_FINALLY) {
                    PycRef<ASTBlock> final = curblock;
                    nxscriptpp_checked_block_pop(blocks);

                    restore_snapshot();

                    curblock = nxscriptpp_checked_block_top(blocks);
                    curblock->append(final.cast<ASTNode>());
                    isFinally = true;
                } else if (mod->majorVer() == 2 && mod->minorVer() == 7 &&
                           curblock->blktype() == ASTBlock::BLK_CONTAINER) {
                    // Terminal handlers were already attached at return/raise.
                    const auto container = curblock.cast<ASTContainerBlock>();
                    if (container->get_shared_exit() >= 0)
                        container->setEnd(pos);
                    if (continue_protected_body(container))
                        break;
                    if (container->hasExcept() && (container->end() != pos || container->hasFinally())) {
                        // The handler's saved stack was consumed at its terminal exit.
                        // The else region needs its own history entry for normal cleanup.
                        stack_hist.push(stack);
                        PycRef<ASTBlock> alternate = new ASTBlock(ASTBlock::BLK_ELSE, container->end());
                        alternate->init();
                        blocks.push(alternate);
                        curblock = alternate;
                    }
                } else if (curblock->blktype() == ASTBlock::BLK_EXCEPT) {
                    nxscriptpp_checked_block_pop(blocks);
                    PycRef<ASTBlock> prev = curblock;

                    bool isUninitAsyncFor = false;
                    if (nxscriptpp_checked_block_top(blocks)->blktype() == ASTBlock::BLK_CONTAINER) {
                        auto container = nxscriptpp_checked_block_top(blocks);
                        nxscriptpp_checked_block_pop(blocks);
                        auto asyncForBlock = nxscriptpp_checked_block_top(blocks);
                        isUninitAsyncFor = asyncForBlock->blktype() == ASTBlock::BLK_ASYNCFOR && !asyncForBlock->inited();
                        if (isUninitAsyncFor) {
                            auto tryBlock = container->nodes().front().cast<ASTBlock>();
                            if (!tryBlock->nodes().empty() && tryBlock->blktype() == ASTBlock::BLK_TRY) {
                                auto store = tryBlock->nodes().front().try_cast<ASTStore>();
                                if (store) {
                                    asyncForBlock.cast<ASTIterBlock>()->setIndex(store->dest());
                                }
                            }
                            curblock = nxscriptpp_checked_block_top(blocks);
                            restore_snapshot();
                            if (!curblock->inited())
                                fprintf(stderr, "Error when decompiling 'async for'.\n");
                        } else {
                            blocks.push(container);
                        }
                    }

                    if (!isUninitAsyncFor) {
                        const auto container = nxscriptpp_checked_block_top(blocks).try_cast<ASTContainerBlock>();
                        if (container && container->get_shared_exit() >= 0)
                            container->setEnd(pos);
                        const bool before_else = mod->verCompare(2, 7) == 0 && container &&
                            container->end() == pos && prev->end() > pos && !container->hasFinally();
                        if (curblock->size() != 0 || before_else || (container && container->get_shared_exit() >= 0)) {
                            nxscriptpp_checked_block_top(blocks)->append(curblock.cast<ASTNode>());
                        }

                        curblock = nxscriptpp_checked_block_top(blocks);

                        if (container && prev->end() <= pos && !stack_hist.empty() &&
                            continue_protected_body(container, true))
                            break;

                        /* Turn it into an else statement. */
                        if (before_else || curblock->end() != pos || curblock.cast<ASTContainerBlock>()->hasFinally()) {
                            PycRef<ASTBlock> elseblk = new ASTBlock(ASTBlock::BLK_ELSE, prev->end());
                            elseblk->init();
                            blocks.push(elseblk);
                            curblock = nxscriptpp_checked_block_top(blocks);
                        }
                        else {
                            restore_snapshot();
                        }
                    }
                }

                if (curblock->blktype() == ASTBlock::BLK_CONTAINER) {
                    /* This marks the end of the except block(s). */
                    PycRef<ASTContainerBlock> cont = curblock.cast<ASTContainerBlock>();
                    if (!cont->hasFinally() || isFinally) {
                        /* If there's no finally block, pop the container. */
                        nxscriptpp_checked_block_pop(blocks);
                        curblock = nxscriptpp_checked_block_top(blocks);
                        curblock->append(cont.cast<ASTNode>());
                    }
                }
            }
            break;
        case Pyc::EXEC_STMT:
            {
                if (stack.top().type() == ASTNode::NODE_CHAINSTORE) {
                    stack.pop();
                }
                PycRef<ASTNode> loc = stack.top();
                stack.pop();
                PycRef<ASTNode> glob = stack.top();
                stack.pop();
                PycRef<ASTNode> stmt = stack.top();
                stack.pop();

                curblock->append(new ASTExec(stmt, glob, loc));
            }
            break;
        case Pyc::FOR_ITER_A:
        case Pyc::INSTRUMENTED_FOR_ITER_A:
            {
                PycRef<ASTNode> iter = stack.top(); // Iterable
                if (mod->verCompare(3, 12) < 0) {
                    // Do not pop the iterator for py 3.12+
                    stack.pop();
                }
                /* Pop it? Don't pop it? */

                int end;
                bool comprehension = false;

                // before 3.8, there is a SETUP_LOOP instruction with block start and end position,
                //    the operand is usually a jump to a POP_BLOCK instruction
                // after 3.8, block extent has to be inferred implicitly; the operand is a jump to a position after the for block
                if (mod->majorVer() == 3 && mod->minorVer() >= 8) {
                    end = operand;
                    if (mod->verCompare(3, 10) >= 0)
                        end *= sizeof(uint16_t); // // BPO-27129
                    end += pos;
                    comprehension = strcmp(code->name()->value(), "<listcomp>") == 0;
                } else if (hidden_comprehension) {
                    end = pos + operand;
                    comprehension = true;
                } else {
                    PycRef<ASTBlock> top = nxscriptpp_checked_block_top(blocks);
                    end = top->end(); // block end position from SETUP_LOOP
                    bool owns_loop_setup = top->blktype() == ASTBlock::BLK_WHILE;
                    if (owns_loop_setup && mod->verCompare(2, 7) == 0) {
                        // An inlined comprehension can run before the for
                        // loop's iterator is ready or in a while condition.
                        // Only the statement loop exits through POP_BLOCK.
                        const int64_t exit = int64_t(pos) + operand;
                        const auto bytes = code->code();
                        owns_loop_setup = !top->inited() && exit >= pos && exit < end &&
                            exit < bytes->length() &&
                            Pyc::ByteToOpcode(2, 7, static_cast<unsigned char>(bytes->value()[exit])) == Pyc::POP_BLOCK;
                    }
                    if (owns_loop_setup) {
                        nxscriptpp_checked_block_pop(blocks);
                    } else {
                        comprehension = true;
                    }
                }

                PycRef<ASTIterBlock> forblk = new ASTIterBlock(ASTBlock::BLK_FOR, curpos, end, iter);
                forblk->setComprehension(comprehension);
                if (!comprehension && mod->verCompare(2, 7) == 0)
                    forblk->set_exhaustion(pos + operand);
                blocks.push(forblk.cast<ASTBlock>());
                curblock = nxscriptpp_checked_block_top(blocks);

                stack.push(NULL);
            }
            break;
        case Pyc::FOR_LOOP_A:
            {
                PycRef<ASTNode> curidx = stack.top(); // Current index
                stack.pop();
                PycRef<ASTNode> iter = stack.top(); // Iterable
                stack.pop();

                bool comprehension = false;
                PycRef<ASTBlock> top = nxscriptpp_checked_block_top(blocks);
                if (top->blktype() == ASTBlock::BLK_WHILE) {
                    nxscriptpp_checked_block_pop(blocks);
                } else {
                    comprehension = true;
                }
                PycRef<ASTIterBlock> forblk = new ASTIterBlock(ASTBlock::BLK_FOR, curpos, top->end(), iter);
                forblk->setComprehension(comprehension);
                blocks.push(forblk.cast<ASTBlock>());
                curblock = nxscriptpp_checked_block_top(blocks);

                /* Python Docs say:
                      "push the sequence, the incremented counter,
                       and the current item onto the stack." */
                stack.push(iter);
                stack.push(curidx);
                stack.push(NULL); // We can totally hack this >_>
            }
            break;
        case Pyc::GET_AITER:
            {
                // Logic similar to FOR_ITER_A
                PycRef<ASTNode> iter = stack.top(); // Iterable
                stack.pop();

                PycRef<ASTBlock> top = nxscriptpp_checked_block_top(blocks);
                if (top->blktype() == ASTBlock::BLK_WHILE) {
                    nxscriptpp_checked_block_pop(blocks);
                    PycRef<ASTIterBlock> forblk = new ASTIterBlock(ASTBlock::BLK_ASYNCFOR, curpos, top->end(), iter);
                    blocks.push(forblk.cast<ASTBlock>());
                    curblock = nxscriptpp_checked_block_top(blocks);
                    stack.push(nullptr);
                } else {
                     fprintf(stderr, "Unsupported use of GET_AITER outside of SETUP_LOOP\n");
                }
            }
            break;
        case Pyc::GET_ANEXT:
            break;
        case Pyc::FORMAT_VALUE_A:
            {
                auto conversion_flag = static_cast<ASTFormattedValue::ConversionFlag>(operand);
                PycRef<ASTNode> format_spec = nullptr;
                if (conversion_flag & ASTFormattedValue::HAVE_FMT_SPEC) {
                    format_spec = stack.top();
                    stack.pop();
                }
                auto val = stack.top();
                stack.pop();
                stack.push(new ASTFormattedValue(val, conversion_flag, format_spec));
            }
            break;
        case Pyc::GET_AWAITABLE:
            {
                PycRef<ASTNode> object = stack.top();
                stack.pop();
                stack.push(new ASTAwaitable(object));
            }
            break;
        case Pyc::GET_ITER:
        case Pyc::GET_YIELD_FROM_ITER:
            /* We just entirely ignore this */
            break;
        case Pyc::IMPORT_NAME_A:
            if (mod->majorVer() == 1) {
                stack.push(new ASTImport(new ASTName(code->getName(operand)), NULL));
            } else {
                PycRef<ASTNode> fromlist = stack.top();
                stack.pop();
                int level = 0;
                if (mod->verCompare(2, 5) >= 0) {
                    // nxscriptpp: preserve Python 2.7 explicit relative imports.
                    const auto level_node = stack.top();
                    stack.pop();
                    if (mod->majorVer() == 2 && mod->minorVer() == 7) {
                        if (level_node.type() != ASTNode::NODE_OBJECT ||
                            level_node.cast<ASTObject>()->object().type() != PycObject::TYPE_INT)
                            throw std::runtime_error("invalid Python 2.7 import level");
                        level = level_node.cast<ASTObject>()->object().cast<PycInt>()->value();
                        if (level < -1)
                            throw std::runtime_error("invalid Python 2.7 import level");
                        if (level > 0 && (fromlist.type() != ASTNode::NODE_OBJECT ||
                            fromlist.cast<ASTObject>()->object() == Pyc_None))
                            throw std::runtime_error("unsupported relative import without from-list");
                    }
                }
                stack.push(new ASTImport(new ASTName(code->getName(operand)), fromlist, level));
            }
            break;
        case Pyc::IMPORT_FROM_A:
            stack.push(new ASTName(code->getName(operand)));
            break;
        case Pyc::IMPORT_STAR:
            {
                PycRef<ASTNode> import = stack.top();
                stack.pop();
                curblock->append(new ASTStore(import, NULL));
            }
            break;
        case Pyc::IS_OP_A:
            {
                PycRef<ASTNode> right = stack.top();
                stack.pop();
                PycRef<ASTNode> left = stack.top();
                stack.pop();
                // The operand will be 0 for 'is' and 1 for 'is not'.
                stack.push(new ASTCompare(left, right, operand ? ASTCompare::CMP_IS_NOT : ASTCompare::CMP_IS));
            }
            break;
        case Pyc::JUMP_IF_FALSE_A:
        case Pyc::JUMP_IF_TRUE_A:
        case Pyc::JUMP_IF_FALSE_OR_POP_A:
        case Pyc::JUMP_IF_TRUE_OR_POP_A:
        case Pyc::POP_JUMP_IF_FALSE_A:
        case Pyc::POP_JUMP_IF_TRUE_A:
        case Pyc::POP_JUMP_FORWARD_IF_FALSE_A:
        case Pyc::POP_JUMP_FORWARD_IF_TRUE_A:
        case Pyc::INSTRUMENTED_POP_JUMP_IF_FALSE_A:
        case Pyc::INSTRUMENTED_POP_JUMP_IF_TRUE_A:
            {
                const bool tested = opcode == Pyc::POP_JUMP_IF_FALSE_A || opcode == Pyc::POP_JUMP_IF_TRUE_A;
                const int alternate_join = curblock->end();
                if (mod->verCompare(2, 7) == 0 && tested && curblock->is_value_alternate() &&
                    pos < alternate_join && alternate_join <= code->code()->length() - 3 &&
                    !stack_hist.empty() && stack.get_size() == stack_hist.top().get_size() + 1) {
                    // CPython threads a test of the false arm through the
                    // ternary's own test: if x if cond else a and b.
                    PycBuffer probe(code->code()->value() + alternate_join, code->code()->length() - alternate_join);
                    int next, dest, at = alternate_join;
                    bc_next(probe, mod, next, dest, at);
                    if (next == opcode && dest == operand) {
                        const auto left = StackPopTop(stack);
                        value_conditions.push_back({alternate_join, stack.get_size(), left,
                            opcode == Pyc::POP_JUMP_IF_FALSE_A ? ASTBinary::BIN_LOG_AND : ASTBinary::BIN_LOG_OR,
                            curblock});
                        break;
                    }
                }
                const int prior_test = previous_test;
                if (tested)
                    previous_test = curpos;
                const bool in_comprehension = curblock->blktype() == ASTBlock::BLK_FOR &&
                    curblock.cast<ASTIterBlock>()->isComprehension();
                if (mod->verCompare(2, 7) == 0 && tested && value_conditions.empty() &&
                    comparison_chains.empty() && comprehension_alternatives.empty() &&
                    filter_conjunctions.empty()) {
                    if (!tested_condition && operand >= 0 && operand != pos && operand < code->code()->length() &&
                        (operand > pos || curblock->blktype() == ASTBlock::BLK_WHILE ||
                         curblock->blktype() == ASTBlock::BLK_ELSE ||
                         (curblock->blktype() == ASTBlock::BLK_FOR && !in_comprehension))) {
                        const int limit = curblock->end() > pos ? curblock->end() : code->code()->length();
                        tested_condition = find_test_condition(*code, source, mod, pos,
                            {curpos, pos, operand, opcode == Pyc::POP_JUMP_IF_TRUE_A}, limit, blocks,
                            in_comprehension);
                    }
                    if (tested_condition &&
                        tested_condition->terms[tested_condition->values.size()].end <= pos) {
                        if (tested_condition->terms[tested_condition->values.size()].end != pos || stack.empty())
                            throw std::runtime_error("unexpected tested condition operand");
                        tested_condition->values.push_back(StackPopTop(stack));
                        if (tested_condition->values.size() < tested_condition->terms.size())
                            break;
                        stack.push(build_test_expression(*tested_condition));
                        opcode = Pyc::POP_JUMP_IF_FALSE_A;
                        operand = tested_condition->failure;
                        tested_condition.reset();
                    }
                }

                if (mod->majorVer() == 2 && mod->minorVer() == 7 &&
                    (opcode == Pyc::JUMP_IF_FALSE_OR_POP_A || opcode == Pyc::JUMP_IF_TRUE_OR_POP_A)) {
                    if (operand <= pos || operand >= code->code()->length())
                        throw std::runtime_error("invalid value condition target");
                    // Chained comparisons have a distinct stack-cleanup edge.
                    PycBuffer target(code->code()->value() + operand, code->code()->length() - operand);
                    int target_op, target_arg, target_pos = operand;
                    bc_next(target, mod, target_op, target_arg, target_pos);
                    bool comparison_cleanup = false;
                    if (target_op == Pyc::ROT_TWO && !target.atEof()) {
                        bc_next(target, mod, target_op, target_arg, target_pos);
                        comparison_cleanup = target_op == Pyc::POP_TOP;
                    }
                    if (!comparison_cleanup) {
                        if (stack.empty())
                            throw std::runtime_error("missing value condition operand");
                        auto left = StackPopTop(stack);
                        const bool disjunction = opcode == Pyc::JUMP_IF_TRUE_OR_POP_A;
                        const auto operation = disjunction ? ASTBinary::BIN_LOG_OR : ASTBinary::BIN_LOG_AND;
                        // Mixed value expressions use a tested prefix, e.g. (a and b) or c.
                        while (curblock->size() == 0 && curblock->end() == pos &&
                               curblock->inited() == ASTCondBlock::PRE_POPPED &&
                               (curblock->blktype() == ASTBlock::BLK_IF || curblock->blktype() == ASTBlock::BLK_ELIF)) {
                            const auto prefix = curblock.cast<ASTCondBlock>();
                            if (prefix->negative() == disjunction)
                                break;
                            if (stack_hist.empty() || stack_hist.top().get_size() != stack.get_size())
                                throw std::runtime_error("invalid mixed value condition stack");
                            // The guard covers all value tests sharing this join.
                            // Assemble them before combining with the guard.
                            while (!value_conditions.empty()) {
                                const auto& pending = value_conditions.back();
                                if (pending.owner != curblock || pending.end != operand ||
                                    pending.operation != operation || pending.stack_base != stack.get_size())
                                    break;
                                left = new ASTBinary(pending.left, left, operation);
                                value_conditions.pop_back();
                            }
                            left = new ASTBinary(prefix->cond(), left,
                                prefix->negative() ? ASTBinary::BIN_LOG_OR : ASTBinary::BIN_LOG_AND);
                            stack_hist.pop();
                            nxscriptpp_checked_block_pop(blocks);
                            curblock = nxscriptpp_checked_block_top(blocks);
                        }
                        if (!value_conditions.empty() && operand > value_conditions.back().end)
                            throw std::runtime_error("unsupported value condition nesting");
                        value_conditions.push_back({operand, stack.get_size(), left, operation, curblock});
                        break;
                    }
                }
                PycRef<ASTNode> cond = stack.top();
                PycRef<ASTCondBlock> ifblk;
                int popped = ASTCondBlock::UNINITED;

                if (opcode == Pyc::POP_JUMP_IF_FALSE_A
                        || opcode == Pyc::POP_JUMP_IF_TRUE_A
                        || opcode == Pyc::POP_JUMP_FORWARD_IF_FALSE_A
                        || opcode == Pyc::POP_JUMP_FORWARD_IF_TRUE_A
                        || opcode == Pyc::INSTRUMENTED_POP_JUMP_IF_FALSE_A
                        || opcode == Pyc::INSTRUMENTED_POP_JUMP_IF_TRUE_A) {
                    /* Pop condition before the jump */
                    stack.pop();
                    popped = ASTCondBlock::PRE_POPPED;
                }

                bool starts_elif = mod->verCompare(2, 7) != 0 ||
                    curblock->inited() == ASTCondBlock::PRE_POPPED;
                // A nested conditional can join before the outer else
                // ends. Its own closing transfer identifies that join.
                if (mod->verCompare(2, 7) == 0 && starts_elif &&
                    curblock->blktype() == ASTBlock::BLK_ELSE && curblock->size() == 0 &&
                    popped == ASTCondBlock::PRE_POPPED && operand > pos &&
                    operand < curblock->end() && operand <= code->code()->length()) {
                    auto suite = source;
                    int body = pos, alternate = operand;
                    if (opcode == Pyc::POP_JUMP_IF_TRUE_A) {
                        // A disjunction may jump to the true suite first.
                        // Only its final test identifies the false suite.
                        auto probe = source;
                        int at = pos;
                        TestedTerm term{};
                        for (int scanned = 0; scanned < 8 && at < operand &&
                             read_next_test(probe, mod, at, term); ++scanned) {
                            if (term.taken_when_true && term.taken == operand)
                                continue;
                            if (!term.taken_when_true && at == operand) {
                                suite = probe;
                                body = at;
                                alternate = term.taken;
                            }
                            break;
                        }
                    }
                    if (opcode == Pyc::POP_JUMP_IF_FALSE_A &&
                        operand <= code->code()->length() - 6) {
                        // An assertion at the start of an else is a
                        // statement in that suite. Its failure is not an elif.
                        auto test = source;
                        int at = pos;
                        TestedTerm last{};
                        if (read_next_test(test, mod, at, last) && at == operand && last.taken_when_true &&
                            last.taken == operand + 6 && last.taken < curblock->end()) {
                            int op, arg;
                            bc_next(test, mod, op, arg, at);
                            if (op == Pyc::LOAD_GLOBAL_A && code->getName(arg)->isEqual("AssertionError")) {
                                bc_next(test, mod, op, arg, at);
                                if (op == Pyc::RAISE_VARARGS_A && arg == 1 && at == last.taken)
                                    starts_elif = false;
                            }
                        }
                    }
                    if (starts_elif && alternate - body >= 3 && alternate < curblock->end() &&
                        alternate <= code->code()->length()) {
                        const auto* suffix = reinterpret_cast<const unsigned char*>(code->code()->value() + alternate - 3);
                        const int op = Pyc::ByteToOpcode(2, 7, suffix[0]);
                        const int arg = suffix[1] | (int(suffix[2]) << 8);
                        const int64_t join = op == Pyc::JUMP_FORWARD_A ? int64_t(alternate) + arg : arg;
                        // A terminal raise has no separator jump. Its false
                        // path still belongs to this alternate until its join.
                        const bool nested = op == Pyc::RAISE_VARARGS_A ||
                            ((op == Pyc::JUMP_FORWARD_A || op == Pyc::JUMP_ABSOLUTE_A) &&
                             join >= alternate && join < curblock->end());
                        if (nested) {
                            int at = body, next, unused;
                            while (at < alternate - 3)
                                bc_next(suite, mod, next, unused, at);
                            starts_elif = at != alternate - 3;
                        }
                    }
                }
                // An else suite may start with a conditional value. A
                // statement branch leaves no operand at its closing jump.
                if (mod->verCompare(2, 7) == 0 && starts_elif &&
                    curblock->blktype() == ASTBlock::BLK_ELSE && curblock->size() == 0 &&
                    popped == ASTCondBlock::PRE_POPPED && operand > pos &&
                    operand < curblock->end() &&
                    has_value_alternate(source, mod, pos, operand, curblock->end()))
                    starts_elif = false;

                /* Store the current stack for the else statement(s) */
                stack_hist.push(stack);

                if (opcode == Pyc::JUMP_IF_FALSE_OR_POP_A
                        || opcode == Pyc::JUMP_IF_TRUE_OR_POP_A) {
                    /* Pop condition only if condition is met */
                    stack.pop();
                    popped = ASTCondBlock::POPPED;
                }

                /* "Jump if true" means "Jump if not false" */
                bool neg = opcode == Pyc::JUMP_IF_TRUE_A
                        || opcode == Pyc::JUMP_IF_TRUE_OR_POP_A
                        || opcode == Pyc::POP_JUMP_IF_TRUE_A
                        || opcode == Pyc::POP_JUMP_FORWARD_IF_TRUE_A
                        || opcode == Pyc::INSTRUMENTED_POP_JUMP_IF_TRUE_A;

                int offs = operand;
                if (mod->verCompare(3, 10) >= 0)
                    offs *= sizeof(uint16_t); // // BPO-27129
                if (mod->verCompare(3, 12) >= 0
                        || opcode == Pyc::JUMP_IF_FALSE_A
                        || opcode == Pyc::JUMP_IF_TRUE_A
                        || opcode == Pyc::POP_JUMP_FORWARD_IF_TRUE_A
                        || opcode == Pyc::POP_JUMP_FORWARD_IF_FALSE_A) {
                    /* Offset is relative in these cases */
                    offs += pos;
                }

                if (mod->verCompare(2, 7) == 0 && popped == ASTCondBlock::PRE_POPPED && offs < curpos &&
                    value_conditions.empty() && comparison_chains.empty() &&
                    (is_conditional_suite(curblock) ||
                     curblock->blktype() == ASTBlock::BLK_EXCEPT ||
                     (curblock->blktype() == ASTBlock::BLK_ELSE && !curblock->is_value_alternate()))) {
                    // An optimized conditional edge can jump directly to
                    // the iterator, with no separate continue instruction.
                    auto enclosing = blocks;
                    while (enclosing.size() > 1) {
                        const auto suite = enclosing.top();
                        if (!is_conditional_suite(suite) &&
                            (suite->blktype() != ASTBlock::BLK_ELSE || suite->is_value_alternate()))
                            break;
                        enclosing.pop();
                    }
                    if (enclosing.size() > 2 && enclosing.top()->blktype() == ASTBlock::BLK_EXCEPT) {
                        const auto clause = enclosing.top().cast<ASTCondBlock>();
                        enclosing.pop();
                        const auto container = enclosing.top().try_cast<ASTContainerBlock>();
                        if (container && !container->hasFinally() &&
                            (container->get_shared_exit() == offs || clause->get_handler_mismatch() >= pos))
                            enclosing.pop();
                    }
                    const auto loop = enclosing.top();
                    const bool for_head = loop->blktype() == ASTBlock::BLK_FOR &&
                        !loop.cast<ASTIterBlock>()->isComprehension() && loop.cast<ASTIterBlock>()->start() == offs;
                    const bool while_head = loop->blktype() == ASTBlock::BLK_WHILE &&
                        loop.cast<ASTCondBlock>()->get_loop_start() == offs;
                    if ((for_head || while_head) && mod->render_explicit_continue()) {
                        PycRef<ASTCondBlock> branch = new ASTCondBlock(ASTBlock::BLK_IF, pos, cond, !neg);
                        branch->init(ASTCondBlock::PRE_POPPED);
                        branch->append(new ASTKeyword(ASTKeyword::KW_CONTINUE));
                        curblock->append(branch.cast<ASTNode>());
                        stack_hist.pop();
                        break;
                    }
                }

                bool starts_guarded_assertion = false;
                if (mod->verCompare(2, 7) == 0 && neg && popped == ASTCondBlock::PRE_POPPED &&
                    curblock->blktype() == ASTBlock::BLK_IF && curblock->size() == 0 &&
                    curblock->end() == offs && offs > pos &&
                    !curblock.cast<ASTCondBlock>()->negative()) {
                    // The enclosing guard's false edge and the assertion's
                    // success edges can share a destination. A trailing
                    // zero-distance jump closes the enclosing guard.
                    auto probe = source;
                    int at = pos;
                    TestedTerm next{};
                    for (unsigned scanned = 0; scanned < 8 && at < offs; ++scanned) {
                        auto after_test = probe;
                        int end = at;
                        if (read_next_test(after_test, mod, end, next) &&
                            next.taken_when_true && next.taken == offs) {
                            probe = after_test;
                            at = end;
                            continue;
                        }
                        int op, arg;
                        bc_next(probe, mod, op, arg, at);
                        if (op == Pyc::LOAD_GLOBAL_A && code->getName(arg)->isEqual("AssertionError") && at < offs) {
                            bc_next(probe, mod, op, arg, at);
                            if (op == Pyc::RAISE_VARARGS_A && arg == 1 && at < offs) {
                                bc_next(probe, mod, op, arg, at);
                                starts_guarded_assertion = op == Pyc::JUMP_FORWARD_A && arg == 0 && at == offs;
                            }
                        }
                        break;
                    }
                }

                bool nested_shared_join = false;
                if (mod->verCompare(2, 7) == 0 && popped == ASTCondBlock::PRE_POPPED &&
                    is_conditional_suite(curblock) && curblock->size() == 0 &&
                    curblock->end() == offs && offs - pos >= 4 && offs <= code->code()->length()) {
                    // A nested statement can share the outer guard's false
                    // edge. Look for its own exit followed by the enclosing
                    // suite's zero-distance closing jump.
                    const auto bytes = code->code();
                    const auto* closing = reinterpret_cast<const unsigned char*>(bytes->value() + offs - 3);
                    if (Pyc::ByteToOpcode(2, 7, closing[0]) == Pyc::JUMP_FORWARD_A &&
                        closing[1] == 0 && closing[2] == 0) {
                        const bool new_line = prior_test >= 0 && line_start_at(curpos) > prior_test;
                        // Confirm that the closing jump is on an instruction
                        // boundary and follows an independent inner exit.
                        auto probe = source;
                        int previous_start = pos, previous_op = Pyc::NOP, previous_arg = 0;
                        int at = pos;
                        while (at < offs - 3) {
                            previous_start = at;
                            bc_next(probe, mod, previous_op, previous_arg, at);
                        }
                        if (at == offs - 3 && previous_op == Pyc::RETURN_VALUE) {
                            nested_shared_join = new_line && mod->prefer_structured_branch();
                        } else if (at == offs - 3 && previous_op == Pyc::JUMP_ABSOLUTE_A &&
                                   previous_arg == offs && previous_start == offs - 6) {
                            blocks.pop();
                            const auto parent = blocks.top();
                            blocks.push(curblock);
                            const bool in_while = parent->blktype() == ASTBlock::BLK_WHILE;
                            nested_shared_join = (in_while && curblock->blktype() == ASTBlock::BLK_IF) ||
                                ((new_line || in_while) && mod->prefer_structured_branch());
                        }
                    }
                }

                bool loop_tail_disjunction = false;
                if (mod->verCompare(2, 7) == 0 && popped == ASTCondBlock::PRE_POPPED &&
                    is_conditional_suite(curblock) && curblock->size() == 0 &&
                    curblock->end() == pos && offs < curpos && !neg &&
                    curblock.cast<ASTCondBlock>()->negative() && blocks.size() > 1) {
                    // The false edge of a tail test can be threaded to
                    // FOR_ITER while the preceding true edge enters its body.
                    blocks.pop();
                    const auto loop = blocks.top();
                    blocks.push(curblock);
                    loop_tail_disjunction = loop->blktype() == ASTBlock::BLK_FOR &&
                        !loop.cast<ASTIterBlock>()->isComprehension() &&
                        loop.cast<ASTIterBlock>()->start() == offs && mod->prefer_structured_branch();
                }

                if (nested_shared_join)
                    curblock.cast<ASTCondBlock>()->mark_separate_body_test();

                if (cond.type() == ASTNode::NODE_COMPARE
                        && cond.cast<ASTCompare>()->op() == ASTCompare::CMP_EXCEPTION) {
                    int except_end = offs;
                    if (curblock->blktype() == ASTBlock::BLK_EXCEPT
                            && curblock.cast<ASTCondBlock>()->cond() == NULL) {
                        const int placeholder_end = curblock->end();
                        nxscriptpp_checked_block_pop(blocks);
                        curblock = nxscriptpp_checked_block_top(blocks);

                        const auto container = curblock.try_cast<ASTContainerBlock>();
                        // The provisional end is the success join. The
                        // mismatch edge delimits this clause.
                        if ((!container || container->get_shared_exit() < 0) &&
                            !begins_handler(offs))
                            except_end = placeholder_end;
                        stack_hist.pop();
                    }

                    ifblk = new ASTCondBlock(ASTBlock::BLK_EXCEPT, except_end, cond.cast<ASTCompare>()->right(), false);
                    if (mod->verCompare(2, 7) == 0) {
                        ifblk->set_handler_entry(pos);
                        ifblk->set_handler_mismatch(offs);
                    }
                } else if (curblock->blktype() == ASTBlock::BLK_ELSE
                           && curblock->size() == 0 && !curblock->is_value_alternate() && starts_elif) {
                    // Only a conditional alternate can be rendered as elif.
                    // Keep the common join when else is collapsed into elif.
                    const int join = curblock->end();
                    nxscriptpp_checked_block_pop(blocks);
                    stack = stack_hist.top();
                    stack_hist.pop();
                    ifblk = new ASTCondBlock(ASTBlock::BLK_ELIF, offs, cond, neg);
                    if (mod->majorVer() == 2 && mod->minorVer() == 7)
                        ifblk->set_join(join);
                } else if (curblock->size() == 0 && !curblock->inited()
                           && curblock->blktype() == ASTBlock::BLK_WHILE &&
                           !(mod->verCompare(2, 7) == 0 && popped == ASTCondBlock::PRE_POPPED &&
                             offs > pos && offs < curblock->end() &&
                             has_value_alternate(source, mod, pos, offs, curblock->end()))) {
                    // SETUP_LOOP also covers evaluation of the iterable or a
                    // conditional value used as the loop test.
                    /* The condition for a while loop */
                    PycRef<ASTBlock> top = nxscriptpp_checked_block_top(blocks);
                    nxscriptpp_checked_block_pop(blocks);
                    ifblk = new ASTCondBlock(top->blktype(), offs, cond, neg);
                    if (mod->verCompare(2, 7) == 0) {
                        ifblk->set_join(top->end());
                        ifblk->set_loop_start(top.cast<ASTCondBlock>()->get_loop_start());
                    }

                    /* We don't store the stack for loops! Pop it! */
                    stack_hist.pop();
                } else if (curblock->size() == 0 && (curblock->end() <= offs || loop_tail_disjunction) &&
                           !nested_shared_join && !starts_guarded_assertion
                           // Only combine tested conditions when their actual edges meet.
                           && (!(mod->majorVer() == 2 && mod->minorVer() == 7 &&
                                 popped == ASTCondBlock::PRE_POPPED &&
                                 curblock->inited() == ASTCondBlock::PRE_POPPED) ||
                               curblock->end() == offs ||
                               nxscriptpp_branch_reaches_body(source, mod, pos, curblock->end()))
                           && (curblock->blktype() == ASTBlock::BLK_IF
                           || curblock->blktype() == ASTBlock::BLK_ELIF
                           || (curblock->blktype() == ASTBlock::BLK_WHILE &&
                               !curblock.cast<ASTCondBlock>()->is_unconditional_loop()))) {
                    PycRef<ASTNode> newcond;
                    PycRef<ASTCondBlock> top = curblock.cast<ASTCondBlock>();
                    PycRef<ASTNode> cond1 = top->cond();
                    nxscriptpp_checked_block_pop(blocks);

                    if (curblock->blktype() == ASTBlock::BLK_WHILE) {
                        stack_hist.pop();
                    } else {
                        FastStack s_top = stack_hist.top();
                        stack_hist.pop();
                        stack_hist.pop();
                        stack_hist.push(s_top);
                    }

                    const bool tested_conditions = mod->majorVer() == 2 && mod->minorVer() == 7 &&
                        popped == ASTCondBlock::PRE_POPPED && top->inited() == ASTCondBlock::PRE_POPPED;
                    if (tested_conditions) {
                        const bool conjunction = top->end() == offs;
                        if (conjunction && top->negative() && neg) {
                            // Two true edges to the same target: retain not (a or b).
                            newcond = new ASTBinary(cond1, cond, ASTBinary::BIN_LOG_OR);
                        } else {
                            if (conjunction ? top->negative() : !top->negative())
                                cond1 = new ASTUnary(cond1, ASTUnary::UN_NOT);
                            if (neg)
                                cond = new ASTUnary(cond, ASTUnary::UN_NOT);
                            newcond = new ASTBinary(cond1, cond,
                                conjunction ? ASTBinary::BIN_LOG_AND : ASTBinary::BIN_LOG_OR);
                            neg = false;
                        }
                    } else if (curblock->end() == offs
                            || (curblock->end() == curpos && !top->negative())) {
                        /* if blah and blah */
                        newcond = new ASTBinary(cond1, cond, ASTBinary::BIN_LOG_AND);
                    } else {
                        /* if blah or blah */
                        newcond = new ASTBinary(cond1, cond, ASTBinary::BIN_LOG_OR);
                    }
                    ifblk = new ASTCondBlock(top->blktype(), offs, newcond, neg);
                    ifblk->set_join(top->get_join());
                    ifblk->set_loop_start(top->get_loop_start());
                    // A separate enclosing guard is not part of the assertion.
                    if (top->is_guarded_assertion())
                        ifblk->mark_guarded_assertion();
                    // Fold a surrounding common-false edge, e.g. a and (b or c).
                    while (tested_conditions && !ifblk->is_guarded_assertion() && !blocks.empty()) {
                        const auto parent = nxscriptpp_checked_block_top(blocks);
                        if (parent->size() != 0 || parent->end() != offs ||
                            parent->inited() != ASTCondBlock::PRE_POPPED ||
                            (parent->blktype() != ASTBlock::BLK_IF &&
                             parent->blktype() != ASTBlock::BLK_ELIF &&
                             parent->blktype() != ASTBlock::BLK_WHILE))
                            break;
                        const auto outer = parent.cast<ASTCondBlock>();
                        if (outer->has_separate_body_test())
                            break;
                        auto left = outer->cond();
                        if (outer->negative())
                            left = new ASTUnary(left, ASTUnary::UN_NOT);
                        if (neg) {
                            newcond = new ASTUnary(newcond, ASTUnary::UN_NOT);
                            neg = false;
                        }
                        newcond = new ASTBinary(left, newcond, ASTBinary::BIN_LOG_AND);
                        if (parent->blktype() == ASTBlock::BLK_WHILE) {
                            if (stack_hist.empty())
                                throw std::runtime_error("invalid loop condition stack history");
                            stack_hist.pop();
                        } else {
                            if (stack_hist.size() < 2)
                                throw std::runtime_error("invalid condition stack history");
                            const auto current = stack_hist.top();
                            stack_hist.pop();
                            stack_hist.pop();
                            stack_hist.push(current);
                        }
                        nxscriptpp_checked_block_pop(blocks);
                        ifblk = new ASTCondBlock(outer->blktype(), offs, newcond, false);
                        ifblk->set_join(outer->get_join());
                        ifblk->set_loop_start(outer->get_loop_start());
                    }
                } else if (curblock->blktype() == ASTBlock::BLK_FOR
                            && curblock.cast<ASTIterBlock>()->isComprehension()
                            && mod->verCompare(2, 7) >= 0) {
                    /* Comprehension condition */
                    const auto loop = curblock.cast<ASTIterBlock>();
                    bool value_branch = false;
                    if (mod->verCompare(2, 7) == 0 && popped == ASTCondBlock::PRE_POPPED && offs > pos && offs < code->code()->length()) {
                        // The true operand finishes with a forward jump over the false operand.
                        auto lookahead = source;
                        int at = pos;
                        while (at < offs) {
                            int op, arg;
                            bc_next(lookahead, mod, op, arg, at);
                            if (at != offs)
                                continue;
                            const bool alternate = !neg && op == Pyc::JUMP_FORWARD_A && arg > 0 &&
                                static_cast<int64_t>(at) + arg < code->code()->length();
                            const bool short_circuit = op == (neg ? Pyc::JUMP_IF_FALSE_OR_POP_A : Pyc::JUMP_IF_TRUE_OR_POP_A) &&
                                arg > offs && arg < code->code()->length();
                            value_branch = alternate || short_circuit;
                        }
                    }
                    if (value_branch) {
                        ifblk = new ASTCondBlock(ASTBlock::BLK_IF, offs, cond, neg);
                        ifblk->init(popped);
                        blocks.push(ifblk.cast<ASTBlock>());
                        curblock = ifblk.cast<ASTBlock>();
                        break;
                    }
                    if (mod->verCompare(2, 7) == 0 && popped == ASTCondBlock::PRE_POPPED) {
                        if (!filter_conjunctions.empty() && filter_conjunctions.back().loop.isIdent(loop)) {
                            const auto prefix = filter_conjunctions.back();
                            if (!neg || pos != prefix.end || offs != prefix.success)
                                throw std::runtime_error("invalid comprehension conjunction edge");
                            cond = new ASTBinary(prefix.left, cond, ASTBinary::BIN_LOG_AND);
                            filter_conjunctions.pop_back();
                        } else if (!neg && offs > pos && offs < code->code()->length()) {
                            auto probe = source;
                            int at = pos, test = Pyc::NOP, success = 0;
                            for (int scanned = 0; at < offs && scanned < 32; ++scanned) {
                                bc_next(probe, mod, test, success, at);
                                if (test != Pyc::LOAD_CONST_A && test != Pyc::LOAD_NAME_A &&
                                    test != Pyc::LOAD_GLOBAL_A && test != Pyc::LOAD_FAST_A &&
                                    test != Pyc::LOAD_DEREF_A && test != Pyc::LOAD_ATTR_A &&
                                    test != Pyc::CALL_FUNCTION_A && test != Pyc::COMPARE_OP_A &&
                                    test != Pyc::BINARY_SUBSCR)
                                    break;
                            }
                            if (at == offs && test == Pyc::POP_JUMP_IF_TRUE_A &&
                                success > offs && success < code->code()->length()) {
                                filter_conjunctions.push_back({loop, offs, success, cond});
                                stack_hist.pop();
                                break;
                            }
                        }
                        const bool pending = !comprehension_alternatives.empty() &&
                            comprehension_alternatives.back().loop.isIdent(loop);
                        if (neg && offs > pos && offs < code->code()->length()) {
                            if (pending) {
                                auto& alternative = comprehension_alternatives.back();
                                if (alternative.body != offs)
                                    throw std::runtime_error("unsupported comprehension filter branches");
                                if (alternative.has_right) {
                                    if (alternative.right_disjunction)
                                        cond = new ASTBinary(*alternative.right_disjunction, cond, ASTBinary::BIN_LOG_OR);
                                    alternative.right_disjunction = cond;
                                } else {
                                    alternative.left = new ASTBinary(alternative.left, cond, ASTBinary::BIN_LOG_OR);
                                }
                            } else {
                                comprehension_alternatives.push_back({loop, offs, cond});
                            }
                            stack_hist.pop();
                            break;
                        }
                        if (pending) {
                            auto& alternative = comprehension_alternatives.back();
                            if (neg || offs != loop->start() || pos > alternative.body)
                                throw std::runtime_error("unsupported comprehension filter join");
                            if (alternative.right_disjunction) {
                                if (pos != alternative.body)
                                    throw std::runtime_error("unsupported nested comprehension disjunction");
                                cond = new ASTBinary(*alternative.right_disjunction, cond, ASTBinary::BIN_LOG_OR);
                            }
                            if (alternative.has_right)
                                cond = new ASTBinary(alternative.right, cond, ASTBinary::BIN_LOG_AND);
                            if (pos < alternative.body) {
                                alternative.right = cond;
                                alternative.has_right = true;
                                stack_hist.pop();
                                break;
                            }
                            cond = new ASTBinary(alternative.left, cond, ASTBinary::BIN_LOG_OR);
                            comprehension_alternatives.pop_back();
                        }
                    }
                    if (hidden_comprehension || (mod->verCompare(2, 7) == 0 && offs == loop->start())) {
                        if (offs != loop->start())
                            throw std::runtime_error("unsupported generator filter edge");
                        if (neg)
                            cond = new ASTUnary(cond, ASTUnary::UN_NOT);
                        if (loop->condition())
                            cond = new ASTBinary(loop->condition(), cond, ASTBinary::BIN_LOG_AND);
                    }
                    loop->setCondition(cond);
                    stack_hist.pop();
                    // TODO: Handle older python versions, where condition
                    // is laid out a little differently.
                    break;
                } else {
                    /* Plain old if statement */
                    ifblk = new ASTCondBlock(ASTBlock::BLK_IF, offs, cond, neg);
                }

                if (popped)
                    ifblk->init(popped);
                if (starts_guarded_assertion)
                    ifblk->mark_guarded_assertion();
                if (mod->verCompare(2, 7) == 0) {
                    ifblk->set_body_start(pos);
                    if (offs < pos)
                        ifblk->set_backward_test();
                }

                blocks.push(ifblk.cast<ASTBlock>());
                curblock = nxscriptpp_checked_block_top(blocks);
            }
            break;
        case Pyc::JUMP_ABSOLUTE_A:
        // bpo-47120: Replaced JUMP_ABSOLUTE by the relative jump JUMP_BACKWARD.
        case Pyc::JUMP_BACKWARD_A:
        case Pyc::JUMP_BACKWARD_NO_INTERRUPT_A:
            {
                int offs = operand;
                if (mod->verCompare(3, 10) >= 0)
                    offs *= sizeof(uint16_t); // // BPO-27129 

                finish_try_else_in_guard(offs);
                close_threaded_suites(offs);
                if (handler_skips_else(offs))
                    break;

                const auto block_type = curblock->blktype();
                if (mod->verCompare(2, 7) == 0 && offs > pos &&
                    (is_conditional_suite(curblock) || block_type == ASTBlock::BLK_ELSE) &&
                    !curblock->is_value_alternate() && line_start_at(curpos) == curpos) {
                    // An explicit continue can reach the nearest loop through
                    // a forward jump to its backedge.
                    for (auto enclosing = blocks; enclosing.size() > 1; ) {
                        enclosing.pop();
                        const auto loop = enclosing.top();
                        if (loop->blktype() == ASTBlock::BLK_FOR) {
                            const auto iter = loop.cast<ASTIterBlock>();
                            if (!iter->isComprehension() && threads_to_loop_head(*code, mod, offs, iter->start()))
                                curblock->append(new ASTKeyword(ASTKeyword::KW_CONTINUE));
                            break;
                        }
                        if (loop->blktype() == ASTBlock::BLK_WHILE) {
                            if (threads_to_loop_head(*code, mod, offs, loop.cast<ASTCondBlock>()->get_loop_start()))
                                curblock->append(new ASTKeyword(ASTKeyword::KW_CONTINUE));
                            break;
                        }
                    }
                }
                const bool empty_alternate = block_type == ASTBlock::BLK_ELSE &&
                    curblock->size() == 0 && !curblock->is_value_alternate();
                if (mod->verCompare(2, 7) == 0 && offs >= pos && offs == curblock->end() &&
                    (block_type == ASTBlock::BLK_IF || block_type == ASTBlock::BLK_ELIF || empty_alternate) &&
                    !stack_hist.empty() && stack.get_size() == stack_hist.top().get_size()) {
                    // A branch at the tail of another loop guard can share its
                    // false join with a forward jump over a redundant backedge.
                    auto probe = source;
                    int after = pos, next, backedge;
                    if (after < offs)
                        bc_next(probe, mod, next, backedge, after);
                    else
                        next = Pyc::NOP;
                    const bool redundant_forward = pos < offs && after == offs &&
                        next == Pyc::JUMP_FORWARD_A && backedge == 0;
                    if (offs > pos && is_conditional_suite(curblock) && curblock->size() != 0 &&
                        curblock->nodes().back().type() == ASTNode::NODE_KEYWORD &&
                        curblock->nodes().back().cast<ASTKeyword>()->key() == ASTKeyword::KW_CONTINUE) {
                        auto padding = source;
                        int end = pos;
                        while (end < offs) {
                            int op, arg;
                            bc_next(padding, mod, op, arg, end);
                            if (op != Pyc::JUMP_ABSOLUTE_A && op != Pyc::JUMP_FORWARD_A)
                                break;
                            if (end == offs && is_unentered_region(*code, mod, curpos, offs) &&
                                mod->render_explicit_continue()) {
                                const auto branch = curblock;
                                stack_hist.pop();
                                blocks.pop();
                                curblock = blocks.top();
                                curblock->append(branch.cast<ASTNode>());
                                source = padding;
                                pos = end;
                                break;
                            }
                        }
                        if (pos == offs) break;
                    }
                    bool closes_enclosing_test = false;
                    if (after == offs && next == Pyc::JUMP_ABSOLUTE_A && backedge > offs &&
                        blocks.size() > 1) {
                        blocks.pop();
                        const auto parent = blocks.top();
                        blocks.push(curblock);
                        closes_enclosing_test = parent->end() == backedge &&
                            (parent->blktype() == ASTBlock::BLK_IF || parent->blktype() == ASTBlock::BLK_ELIF);
                    }
                    bool closes_for_arm = false;
                    if (after < offs && next == Pyc::JUMP_ABSOLUTE_A &&
                        blocks.size() > 2 && is_conditional_suite(curblock) && mod->prefer_structured_branch()) {
                        auto enclosing = blocks;
                        enclosing.pop();
                        const auto parent = enclosing.top();
                        bool closes_try_else = false;
                        if (parent->blktype() == ASTBlock::BLK_ELSE && !parent->is_value_alternate() &&
                            parent->end() == offs && enclosing.size() > 3) {
                            enclosing.pop();
                            const auto container = enclosing.top().try_cast<ASTContainerBlock>();
                            enclosing.pop();
                            closes_try_else = container && container->hasExcept() && !container->hasFinally() &&
                                container->end() <= curpos && is_conditional_suite(enclosing.top()) &&
                                enclosing.top()->end() == after;
                        } else if (is_conditional_suite(parent) && parent->end() == after) {
                            enclosing.pop();
                        }
                        if (closes_try_else || (is_conditional_suite(parent) && parent->end() == after)) {
                            // The separator can be inside another guard
                            // enclosing the same loop iteration.
                            int suite_limit = code->code()->length();
                            while (enclosing.size() > 1 && is_conditional_suite(enclosing.top())) {
                                const int end = enclosing.top()->end();
                                if (end > curpos)
                                    suite_limit = std::min(suite_limit, end);
                                enclosing.pop();
                            }
                            const auto loop = enclosing.top();
                            int head = backedge;
                            if (loop->blktype() == ASTBlock::BLK_FOR)
                                head = loop.cast<ASTIterBlock>()->start();
                            else if (loop->blktype() == ASTBlock::BLK_WHILE)
                                head = loop.cast<ASTCondBlock>()->get_loop_start();
                            const auto exhaustion = loop_tail_join(*code, mod, enclosing.top(), head, after);
                            // Both transfers return to the same iteration.
                            // The second separates the outer conditional arms.
                            closes_for_arm = exhaustion && offs < *exhaustion &&
                                (closes_try_else || offs < suite_limit) &&
                                threads_to_loop_head(*code, mod, offs, head) &&
                                threads_to_loop_head(*code, mod, backedge, head);
                        }
                    }
                    bool closes_outer_guard = false;
                    if (after < offs && next == Pyc::JUMP_FORWARD_A && backedge == offs - after &&
                        blocks.size() > 2 && is_conditional_suite(curblock)) {
                        auto enclosing = blocks;
                        enclosing.pop();
                        const auto parent = enclosing.top();
                        if (parent->blktype() == ASTBlock::BLK_ELSE && !parent->is_value_alternate() &&
                            parent->end() == offs && enclosing.size() > 2) {
                            enclosing.pop();
                            const auto container = enclosing.top().try_cast<ASTContainerBlock>();
                            if (container && container->hasExcept() && !container->hasFinally() &&
                                container->end() <= curpos)
                                enclosing.pop();
                            else
                                enclosing.push(parent);
                        }
                        closes_outer_guard = is_conditional_suite(enclosing.top()) &&
                            enclosing.top()->end() == after;
                    }
                    bool closes_handler_guard = false;
                    if (after < offs && (next == Pyc::JUMP_FORWARD_A || next == Pyc::JUMP_ABSOLUTE_A) &&
                        is_conditional_suite(curblock) && ends_handlers(after) && blocks.size() > 2) {
                        auto enclosing = blocks;
                        enclosing.pop();
                        const auto handler = enclosing.top().try_cast<ASTCondBlock>();
                        const int64_t separator = next == Pyc::JUMP_FORWARD_A ? int64_t(after) + backedge : backedge;
                        if (handler && handler->blktype() == ASTBlock::BLK_EXCEPT &&
                            handler->get_handler_mismatch() == after &&
                            separator > after && separator <= code->code()->length()) {
                            const auto target = forward_destination(*code, mod, offs);
                            closes_handler_guard = target &&
                                target == forward_destination(*code, mod, static_cast<int>(separator));
                        }
                    }
                    if (closes_for_arm || closes_outer_guard || closes_handler_guard ||
                        (after == offs && (pos == offs || redundant_forward ||
                         closes_enclosing_test || (next == Pyc::JUMP_ABSOLUTE_A && backedge < pos)))) {
                        const auto branch = curblock;
                        nxscriptpp_checked_block_pop(blocks);
                        curblock = nxscriptpp_checked_block_top(blocks);
                        stack_hist.pop();
                        curblock->append(branch.cast<ASTNode>());
                        if (redundant_forward && curblock->end() != offs) {
                            source = probe;
                            pos = after;
                        }
                        break;
                    }
                }

                if (mod->verCompare(2, 7) == 0 && blocks.size() > 1 &&
                    curblock->blktype() == ASTBlock::BLK_EXCEPT) {
                    const auto handler = curblock;
                    nxscriptpp_checked_block_pop(blocks);
                    const auto container = nxscriptpp_checked_block_top(blocks).try_cast<ASTContainerBlock>();
                    blocks.push(handler);
                    if (container && container->get_shared_exit() == offs) {
                        if (handler->end() == pos)
                            break;
                        if (handler->end() == 0 && !source.atEof()) {
                            auto probe = source;
                            int after = pos, next, arg;
                            bc_next(probe, mod, next, arg, after);
                            if (next == Pyc::END_FINALLY)
                                break;
                        }
                    }
                }

                if (offs < pos) {
                    const auto finish_unconditional_loop = [&] {
                        if (mod->verCompare(2, 7) != 0 || curblock->blktype() != ASTBlock::BLK_WHILE ||
                            curblock->end() != pos)
                            return false;
                        const auto loop = curblock.cast<ASTCondBlock>();
                        if (!loop->is_unconditional_loop() || loop->get_loop_start() != offs)
                            return false;
                        nxscriptpp_checked_block_pop(blocks);
                        curblock = nxscriptpp_checked_block_top(blocks);
                        curblock->append(loop.cast<ASTNode>());
                        return true;
                    };
                    if (mod->verCompare(2, 7) == 0 && curblock->end() == offs &&
                        line_start_at(curpos) != curpos && line_start_at(pos) == pos && !source.atEof()) {
                        auto following = source;
                        int end = pos, next, arg;
                        bc_next(following, mod, next, arg, end);
                        if (next == Pyc::JUMP_ABSOLUTE_A && arg == offs && !following.atEof()) {
                            bc_next(following, mod, next, arg, end);
                            const auto destination = next == Pyc::JUMP_FORWARD_A ? int64_t(end) + arg : arg;
                            if ((next == Pyc::JUMP_FORWARD_A || next == Pyc::JUMP_ABSOLUTE_A) &&
                                destination >= end && destination <= code->code()->length()) {
                                auto enclosing = blocks;
                                std::size_t suites = 0;
                                while (enclosing.size() > 2 && enclosing.top()->end() == offs &&
                                       !enclosing.top()->is_value_alternate() &&
                                       (is_conditional_suite(enclosing.top()) ||
                                        enclosing.top()->blktype() == ASTBlock::BLK_ELSE)) {
                                    enclosing.pop();
                                    ++suites;
                                }
                                const auto owner = enclosing.top();
                                const auto common = forward_destination(*code, mod, static_cast<int>(destination));
                                if (suites && stack_hist.size() >= suites && is_conditional_suite(owner) &&
                                    (owner->end() == destination ||
                                     (owner->end() == end && owner.cast<ASTCondBlock>()->get_join() == destination) ||
                                     (owner->end() >= end && common && forward_destination(*code, mod, owner->end()) == common))) {
                                    // The first backedge ends the inner
                                    // guards. The source-line continue
                                    // belongs to their enclosing suite.
                                    for (; suites; --suites) {
                                        const auto suite = curblock;
                                        blocks.pop();
                                        curblock = blocks.top();
                                        stack = stack_hist.top();
                                        stack_hist.pop();
                                        if (suite->blktype() != ASTBlock::BLK_ELSE || suite->size())
                                            curblock->append(suite.cast<ASTNode>());
                                    }
                                    break;
                                }
                            }
                        }
                    }
                    if (mod->verCompare(2, 7) == 0 && curblock->blktype() == ASTBlock::BLK_EXCEPT &&
                        curblock->end() == pos && line_start_at(curpos) != curpos &&
                        curblock->size() > 0 && curblock->nodes().back().type() == ASTNode::NODE_KEYWORD &&
                        curblock->nodes().back().cast<ASTKeyword>()->key() == ASTKeyword::KW_CONTINUE) {
                        // The compiler appended a handler exit behind an
                        // explicit continue and threaded it to the same loop.
                        break;
                    }
                    const bool empty_elif = mod->verCompare(2, 7) == 0 && block_type == ASTBlock::BLK_ELIF &&
                        curblock->size() == 0 && curblock->end() == pos &&
                        curblock.cast<ASTCondBlock>()->get_join() > pos;
                    const bool elif_ends_at_loop_exit = curpos == exhausted_loop_separator &&
                        block_type == ASTBlock::BLK_ELIF && curblock->end() == pos;
                    if (mod->verCompare(2, 7) == 0 && !stack_hist.empty() && blocks.size() > 1 &&
                        (curblock->end() >= pos || curblock->end() == offs) &&
                        (empty_elif || elif_ends_at_loop_exit || line_start_at(curpos) != curpos)) {
                        auto enclosing = blocks;
                        const bool same_depth = stack.get_size() == stack_hist.top().get_size();
                        std::size_t children = 0;
                        while (enclosing.size() > 2) {
                            const auto child = enclosing.top();
                            const auto end = child->end();
                            if (child->is_value_alternate())
                                break;
                            const bool finishes_alternate = child->blktype() == ASTBlock::BLK_ELSE && end == pos;
                            const bool threaded = (is_conditional_suite(child) || child->blktype() == ASTBlock::BLK_ELSE) &&
                                (end == offs || (end > pos && threads_to_loop_head(*code, mod, end, offs)));
                            if (!finishes_alternate && !threaded)
                                break;
                            enclosing.pop();
                            ++children;
                        }
                        const auto branch = enclosing.top();
                        if (mod->prefer_structured_branch() && is_conditional_suite(branch) &&
                            branch->end() == pos && (branch->size() != 0 || children || empty_elif) &&
                            enclosing.size() > 1 && same_depth && stack_hist.size() > children) {
                            enclosing.pop();
                            const auto owner = enclosing.top();
                            int suite_limit = code->code()->length();
                            while (enclosing.size() > 1 &&
                                   (is_conditional_suite(enclosing.top()) ||
                                    enclosing.top()->blktype() == ASTBlock::BLK_ELSE)) {
                                const auto suite = enclosing.top();
                                if (suite->is_value_alternate() || suite->end() == pos ||
                                    (suite->end() > 0 && suite->end() < pos && suite->end() != offs))
                                    break;
                                if (suite->end() > pos)
                                    suite_limit = std::min(suite_limit, suite->end());
                                enclosing.pop();
                            }
                            const auto loop = enclosing.top();
                            const auto join = loop_tail_join(*code, mod, loop, offs, pos);
                            if (join && (!empty_elif || branch.cast<ASTCondBlock>()->get_join() ==
                                            std::min(suite_limit, *join))) {
                                // An empty elif can exit directly to the
                                // loop head while its false path opens an else.
                                // An inner alternate and the enclosing true
                                // suite can share this threaded separator.
                                for (; children > 0; --children) {
                                    const auto alternate = curblock;
                                    blocks.pop();
                                    curblock = blocks.top();
                                    stack = stack_hist.top();
                                    stack_hist.pop();
                                    curblock->append(alternate.cast<ASTNode>());
                                }
                                blocks.pop();
                                stack = stack_hist.top();
                                owner->append(branch.cast<ASTNode>());
                                curblock = new ASTBlock(ASTBlock::BLK_ELSE, std::min(suite_limit, *join));
                                curblock->init(ASTCondBlock::PRE_POPPED);
                                blocks.push(curblock);
                                break;
                            }
                        }
                    }
                    if (mod->verCompare(2, 7) == 0 && blocks.size() > 1 &&
                        curblock->blktype() == ASTBlock::BLK_CONTAINER) {
                        const auto container = curblock.cast<ASTContainerBlock>();
                        if (!container->hasFinally() && container->except() == pos) {
                            nxscriptpp_checked_block_pop(blocks);
                            const auto loop = nxscriptpp_checked_block_top(blocks);
                            blocks.push(container.cast<ASTBlock>());
                            const bool for_head = loop->blktype() == ASTBlock::BLK_FOR &&
                                !loop.cast<ASTIterBlock>()->isComprehension() && loop.cast<ASTIterBlock>()->start() == offs;
                            const bool while_head = loop->blktype() == ASTBlock::BLK_WHILE &&
                                loop.cast<ASTCondBlock>()->get_loop_start() == offs;
                            if (for_head || while_head) {
                                container->set_shared_exit(offs);
                                stack_hist.push(stack);
                                const auto handler = PycRef<ASTBlock>(new ASTCondBlock(ASTBlock::BLK_EXCEPT, 0, nullptr));
                                handler->init();
                                blocks.push(handler);
                                curblock = handler;
                                break;
                            }
                        }
                    }
                    if (mod->verCompare(2, 7) == 0 && curblock->blktype() == ASTBlock::BLK_ELSE &&
                        curblock->size() == 0 && !curblock->is_value_alternate() &&
                        blocks.size() >= 4 && stack_hist.size() >= 2 && !source.atEof() &&
                        Pyc::ByteToOpcode(2, 7,
                            static_cast<unsigned char>(code->code()->value()[pos])) == Pyc::END_FINALLY) {
                        auto enclosing = blocks;
                        enclosing.pop();
                        const auto handler = enclosing.top().try_cast<ASTCondBlock>();
                        enclosing.pop();
                        const auto container = enclosing.top().try_cast<ASTContainerBlock>();
                        enclosing.pop();
                        const int success = pos + 1;
                        if (handler && handler->blktype() == ASTBlock::BLK_EXCEPT && container &&
                            !container->hasFinally() && container->end() == success &&
                            curblock->end() == success) {
                            const auto loop = enclosing.top();
                            if (const auto exit = loop_tail_join(*code, mod, loop, offs, success)) {
                                // The handler rejoins the loop. Only the
                                // successful try enters the subsequent else.
                                handler->setEnd(*exit - 3);
                                stack = stack_hist.top();
                                stack_hist.pop();
                                blocks.pop();
                                curblock = handler;
                                break;
                            }
                        }
                    }
                    if (mod->verCompare(2, 7) == 0 && blocks.size() > 1 &&
                        (curblock->blktype() == ASTBlock::BLK_IF || curblock->blktype() == ASTBlock::BLK_ELIF) &&
                        curblock->end() == offs && !stack_hist.empty()) {
                        auto probe = source;
                        int after = pos, next, arg;
                        bc_next(probe, mod, next, arg, after);
                        int last_backedge = pos;
                        while (next == Pyc::JUMP_ABSOLUTE_A && arg == offs) {
                            last_backedge = after;
                            if (probe.atEof())
                                break;
                            bc_next(probe, mod, next, arg, after);
                        }
                        const auto branch = curblock;
                        nxscriptpp_checked_block_pop(blocks);
                        const auto owner = nxscriptpp_checked_block_top(blocks);
                        const bool owner_separator = is_conditional_suite(owner) && owner->end() == after &&
                            next == Pyc::JUMP_FORWARD_A && arg >= 0 &&
                            arg <= code->code()->length() - after && line_start_at(curpos) != curpos;
                        if (owner_separator) {
                            auto ancestors = blocks;
                            while (ancestors.size() > 1 && (is_conditional_suite(ancestors.top()) ||
                                   ancestors.top()->blktype() == ASTBlock::BLK_ELSE))
                                ancestors.pop();
                            const auto loop = ancestors.top();
                            const bool owned_head = (loop->blktype() == ASTBlock::BLK_FOR &&
                                !loop.cast<ASTIterBlock>()->isComprehension() && loop.cast<ASTIterBlock>()->start() == offs) ||
                                (loop->blktype() == ASTBlock::BLK_WHILE &&
                                 loop.cast<ASTCondBlock>()->get_loop_start() == offs);
                            if (owned_head && arg <= loop->end() - after) {
                                // The true suite's backedge is followed by
                                // the enclosing guard's own separator.
                                stack = stack_hist.top();
                                stack_hist.pop();
                                owner->append(branch.cast<ASTNode>());
                                curblock = owner;
                                break;
                            }
                        }
                        const bool constant_while_tail = last_backedge > pos &&
                            owner->blktype() == ASTBlock::BLK_WHILE && owner->end() == last_backedge &&
                            owner.cast<ASTCondBlock>()->is_unconditional_loop() && line_start_at(curpos) != curpos;
                        if (next == Pyc::POP_BLOCK || constant_while_tail) {
                            // A constant-true while has no POP_BLOCK at its last backedge.
                            auto loop = owner;
                            if (owner->blktype() == ASTBlock::BLK_ELSE && owner->end() == after - 1 &&
                                blocks.size() > 1) {
                                blocks.pop();
                                loop = blocks.top();
                                blocks.push(owner);
                            }
                            const bool for_head = loop->blktype() == ASTBlock::BLK_FOR &&
                                !loop.cast<ASTIterBlock>()->isComprehension() && loop.cast<ASTIterBlock>()->start() == offs;
                            const bool while_head = owner == loop && loop->blktype() == ASTBlock::BLK_WHILE &&
                                loop.cast<ASTCondBlock>()->get_loop_start() == offs;
                            if (for_head || while_head) {
                                stack = stack_hist.top();
                                stack_hist.pop();
                                owner->append(branch.cast<ASTNode>());
                                curblock = owner;
                                break;
                            }
                        }
                        blocks.push(branch);
                    }
                    if (finish_unconditional_loop())
                        break;
                    if (mod->verCompare(2, 7) == 0 && curblock->blktype() == ASTBlock::BLK_WHILE &&
                        curblock.cast<ASTCondBlock>()->get_loop_start() == offs && !source.atEof()) {
                        auto probe = source;
                        int after = pos, next, arg;
                        bc_next(probe, mod, next, arg, after);
                        if (next == Pyc::POP_BLOCK)
                            break;
                    }
                    if (curblock->blktype() == ASTBlock::BLK_FOR) {
                        bool is_jump_to_start = offs == curblock.cast<ASTIterBlock>()->start();
                        bool should_pop_for_block = curblock.cast<ASTIterBlock>()->isComprehension();
                        // in v3.8, SETUP_LOOP is deprecated and for blocks aren't terminated by POP_BLOCK, so we add them here
                        bool should_add_for_block = mod->majorVer() == 3 && mod->minorVer() >= 8 && is_jump_to_start && !curblock.cast<ASTIterBlock>()->isComprehension();

                        if (should_pop_for_block || should_add_for_block) {
                            PycRef<ASTNode> top = stack.top();

                            if (top.type() == ASTNode::NODE_COMPREHENSION) {
                                PycRef<ASTComprehension> comp = top.cast<ASTComprehension>();

                                comp->addGenerator(curblock.cast<ASTIterBlock>());
                            }

                            PycRef<ASTBlock> tmp = curblock;
                            nxscriptpp_checked_block_pop(blocks);
                            curblock = nxscriptpp_checked_block_top(blocks);
                            if (should_add_for_block) {
                                curblock->append(tmp.cast<ASTNode>());
                            }
                        }
                    } else if (curblock->blktype() == ASTBlock::BLK_ELSE) {
                        bool explicit_continue = false;
                        bool shared_continue = false;
                        if (mod->verCompare(2, 7) == 0 && line_start_at(curpos) == curpos) {
                            for (auto enclosing = blocks; enclosing.size() > 1; ) {
                                enclosing.pop();
                                const auto loop = enclosing.top();
                                if (loop->blktype() == ASTBlock::BLK_FOR) {
                                    const auto iter = loop.cast<ASTIterBlock>();
                                    explicit_continue = !iter->isComprehension() && iter->start() == offs;
                                    break;
                                }
                                if (loop->blktype() == ASTBlock::BLK_WHILE) {
                                    explicit_continue = loop.cast<ASTCondBlock>()->get_loop_start() == offs;
                                    break;
                                }
                            }
                        }
                        if (explicit_continue && blocks.size() > 2 && !curblock->is_value_alternate() &&
                            !source.atEof()) {
                            auto probe = source;
                            int at = pos, next, arg;
                            bc_next(probe, mod, next, arg, at);
                            auto enclosing = blocks;
                            enclosing.pop();
                            const auto owner = enclosing.top();
                            const bool separator = (next == Pyc::JUMP_FORWARD_A && arg == 0) ||
                                (next == Pyc::JUMP_ABSOLUTE_A && arg > at && arg <= code->code()->length());
                            if (separator && is_conditional_suite(owner) && owner->end() == at &&
                                curblock->end() == at && owner->size()) {
                                const auto preceding = owner->nodes().back().try_cast<ASTCondBlock>();
                                if (preceding && is_conditional_suite(preceding.cast<ASTBlock>()) &&
                                    preceding->get_body_start() >= 0 && preceding->end() <= curpos) {
                                    const auto bytes = code->code();
                                    int offset = preceding->get_body_start();
                                    if (offset < preceding->end()) {
                                        PycBuffer arm(bytes->value() + offset, bytes->length() - offset);
                                        while (offset < preceding->end()) {
                                            bc_next(arm, mod, next, arg, offset);
                                            if (next == Pyc::JUMP_ABSOLUTE_A &&
                                                (arg == curpos || (arg == offs && offset == preceding->end()))) {
                                                // The other arm may jump to the continue
                                                // itself or directly to its loop head.
                                                shared_continue = true;
                                                break;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        if (explicit_continue && !shared_continue)
                            curblock->append(new ASTKeyword(ASTKeyword::KW_CONTINUE));
                        stack = stack_hist.top();
                        stack_hist.pop();

                        nxscriptpp_checked_block_pop(blocks);
                        nxscriptpp_checked_block_top(blocks)->append(curblock.cast<ASTNode>());
                        curblock = nxscriptpp_checked_block_top(blocks);
                        if (shared_continue)
                            curblock->append(new ASTKeyword(ASTKeyword::KW_CONTINUE));
                        // This backedge can end the last alternate and the
                        // constant-true loop that owns it.
                        if (finish_unconditional_loop())
                            break;

                        if (curblock->blktype() == ASTBlock::BLK_CONTAINER
                                && !curblock.cast<ASTContainerBlock>()->hasFinally()) {
                            nxscriptpp_checked_block_pop(blocks);
                            nxscriptpp_checked_block_top(blocks)->append(curblock.cast<ASTNode>());
                            curblock = nxscriptpp_checked_block_top(blocks);
                        }
                    } else {
                        curblock->append(new ASTKeyword(ASTKeyword::KW_CONTINUE));
                    }

                    /* We're in a loop, this jumps back to the start */
                    /* I think we'll just ignore this case... */
                    break; // Bad idea? Probably!
                }

                if (curblock->blktype() == ASTBlock::BLK_CONTAINER) {
                    PycRef<ASTContainerBlock> cont = curblock.cast<ASTContainerBlock>();
                    if (cont->hasExcept() && mod->verCompare(2, 7) == 0 &&
                        pos == cont->except() && !cont->hasFinally() && offs >= pos) {
                        // A guarded try may target the enclosing join directly.
                        // The handler still begins immediately after the jump.
                        cont->set_shared_exit(offs);
                        stack_hist.push(stack);
                        curblock = new ASTCondBlock(ASTBlock::BLK_EXCEPT, 0, nullptr);
                        curblock->init();
                        blocks.push(curblock);
                    } else if (cont->hasExcept() && pos < cont->except()) {
                        PycRef<ASTBlock> except = new ASTCondBlock(ASTBlock::BLK_EXCEPT, 0, NULL, false);
                        except->init();
                        blocks.push(except);
                        curblock = nxscriptpp_checked_block_top(blocks);
                    }
                    break;
                }

                const bool value_arm = mod->verCompare(2, 7) == 0 && offs > pos &&
                    curblock->blktype() == ASTBlock::BLK_IF && curblock->end() == pos &&
                    curblock->inited() == ASTCondBlock::PRE_POPPED && curblock->size() == 0 &&
                    !stack_hist.empty() && stack.get_size() == stack_hist.top().get_size() + 1;
                if (!stack_hist.empty()) {
                    if (!value_arm)
                        stack = stack_hist.top();
                    stack_hist.pop();
                } else {
                    fprintf(stderr, "Warning: Stack history is empty, something wrong might have happened\n");
                }

                PycRef<ASTBlock> prev = curblock;
                PycRef<ASTBlock> nil;
                bool push = true;

                do {
                    nxscriptpp_checked_block_pop(blocks);

                    nxscriptpp_checked_block_top(blocks)->append(prev.cast<ASTNode>());

                    if (prev->blktype() == ASTBlock::BLK_IF
                            || prev->blktype() == ASTBlock::BLK_ELIF) {
                        if (push) {
                            stack_hist.push(stack);
                        }
                        const int parent_end = nxscriptpp_checked_block_top(blocks)->end();
                        const bool own_join = mod->verCompare(2, 7) == 0 && prev->end() == pos &&
                            offs > pos && offs <= code->code()->length() &&
                            (parent_end == 0 || offs <= parent_end ||
                             (is_conditional_suite(nxscriptpp_checked_block_top(blocks)) &&
                              ((parent_end < curpos && threads_to_loop_head(*code, mod, offs, parent_end)) ||
                               (!value_arm && shares_parent_exit(pos, parent_end, offs)))));
                        PycRef<ASTBlock> next = new ASTBlock(ASTBlock::BLK_ELSE,
                            own_join && mod->prefer_structured_branch() ? offs : parent_end);
                        if (value_arm && own_join)
                            next->mark_value_alternate();
                        if (prev->inited() == ASTCondBlock::PRE_POPPED) {
                            next->init(ASTCondBlock::PRE_POPPED);
                        }

                        blocks.push(next.cast<ASTBlock>());
                        prev = nil;
                    } else if (prev->blktype() == ASTBlock::BLK_EXCEPT) {
                        const auto container = nxscriptpp_checked_block_top(blocks).try_cast<ASTContainerBlock>();
                        if (mod->verCompare(2, 7) == 0 && container && container->get_shared_exit() == offs &&
                            !source.atEof() && Pyc::ByteToOpcode(2, 7,
                                static_cast<unsigned char>(code->code()->value()[pos])) == Pyc::END_FINALLY) {
                            // The jump after this handler closes the try.
                            // END_FINALLY cannot start another clause.
                            prev = nil;
                            continue;
                        }
                        if (push) {
                            stack_hist.push(stack);
                        }
                        PycRef<ASTBlock> next = new ASTCondBlock(ASTBlock::BLK_EXCEPT, nxscriptpp_checked_block_top(blocks)->end(), NULL, false);
                        next->init();

                        blocks.push(next.cast<ASTBlock>());
                        prev = nil;
                    } else if (prev->blktype() == ASTBlock::BLK_ELSE) {
                        /* Special case */
                        prev = nxscriptpp_checked_block_top(blocks);
                        if (!push) {
                            stack = stack_hist.top();
                            stack_hist.pop();
                        }
                        push = false;
                    } else {
                        prev = nil;
                    }

                } while (prev != nil);

                curblock = nxscriptpp_checked_block_top(blocks);
            }
            break;
        case Pyc::JUMP_FORWARD_A:
        case Pyc::INSTRUMENTED_JUMP_FORWARD_A:
            {
                if (mod->verCompare(2, 7) == 0 && operand <= code->code()->length() - pos) {
                    finish_try_else_in_guard(int64_t(pos) + operand);
                    close_threaded_suites(pos + operand);
                }
                if (mod->verCompare(2, 7) == 0 && curblock->blktype() == ASTBlock::BLK_MAIN) {
                    if (operand == 0)
                        break;
                    throw std::runtime_error("forward jump has no enclosing region at " +
                        code->name()->strValue() + ":" + std::to_string(curpos) + " -> " + std::to_string(int64_t(pos) + operand));
                }
                // The inner ternary can finish at the outer true arm's jump.
                if (mod->verCompare(2, 7) == 0 && operand > 0 &&
                    curblock->blktype() == ASTBlock::BLK_ELSE && curblock->end() == pos &&
                    curblock->inited() == ASTCondBlock::PRE_POPPED && curblock->size() == 0 &&
                    blocks.size() >= 3 && !stack_hist.empty() && stack_hist.top().get_size() > 0 &&
                    stack.get_size() == stack_hist.top().get_size() + 1) {
                    const auto alternate = curblock;
                    nxscriptpp_checked_block_pop(blocks);
                    const auto parent = nxscriptpp_checked_block_top(blocks);
                    const auto branch = parent->size() == 0 ? nullptr :
                        parent->nodes().back().try_cast<ASTCondBlock>();
                    if (parent->blktype() == ASTBlock::BLK_IF && parent->end() == pos &&
                        branch && branch->blktype() == ASTBlock::BLK_IF && branch->size() == 0) {
                        stack_hist.pop();
                        curblock = parent;
                        parent->append(alternate.cast<ASTNode>());
                        CheckIfExpr(stack, parent, mod);
                    } else {
                        blocks.push(alternate);
                    }
                }

                // The true arm's short circuit can jump straight to the
                // ternary join. Finish that value before reading the false arm.
                if (mod->verCompare(2, 7) == 0 && curblock->end() == pos && curblock->size() == 0 &&
                    (curblock->blktype() == ASTBlock::BLK_IF || curblock->blktype() == ASTBlock::BLK_ELIF)) {
                    while (!value_conditions.empty() && value_conditions.back().end == int64_t(pos) + operand &&
                           value_conditions.back().owner == curblock)
                        finish_value_condition();
                }
                int offs = operand;
                if (mod->verCompare(3, 10) >= 0)
                    offs *= sizeof(uint16_t); // // BPO-27129

                if (curblock->blktype() == ASTBlock::BLK_CONTAINER) {
                    PycRef<ASTContainerBlock> cont = curblock.cast<ASTContainerBlock>();
                    if (cont->hasExcept()) {
                        stack_hist.push(stack);

                        curblock->setEnd(pos+offs);
                        PycRef<ASTBlock> except = new ASTCondBlock(ASTBlock::BLK_EXCEPT, pos+offs, NULL, false);
                        except->init();
                        blocks.push(except);
                        curblock = nxscriptpp_checked_block_top(blocks);
                    }
                    break;
                }

                const bool value_alternate = mod->verCompare(2, 7) == 0 && curblock->end() == pos &&
                    curblock->blktype() == ASTBlock::BLK_IF && curblock->size() == 0 && !stack_hist.empty() &&
                    stack.get_size() == stack_hist.top().get_size() + 1;
                if (handler_skips_else(int64_t(pos) + offs))
                    break;

                if (!stack_hist.empty()) {
                    if (stack.empty()) // if it's part of if-expression, TOS at the moment is the result of "if" part
                        stack = stack_hist.top();
                    stack_hist.pop();
                }

                PycRef<ASTBlock> prev = curblock;
                PycRef<ASTBlock> nil;
                bool push = true;

                do {
                    nxscriptpp_checked_block_pop(blocks);

                    if (!blocks.empty())
                        nxscriptpp_checked_block_top(blocks)->append(prev.cast<ASTNode>());

                    if (prev->blktype() == ASTBlock::BLK_IF
                            || prev->blktype() == ASTBlock::BLK_ELIF) {
                        if (offs == 0) {
                            prev = nil;
                            continue;
                        }

                        if (push) {
                            stack_hist.push(stack);
                        }
                        PycRef<ASTBlock> next = new ASTBlock(ASTBlock::BLK_ELSE, pos+offs);
                        if (value_alternate)
                            next->mark_value_alternate();
                        if (prev->inited() == ASTCondBlock::PRE_POPPED) {
                            next->init(ASTCondBlock::PRE_POPPED);
                        }

                        blocks.push(next.cast<ASTBlock>());
                        prev = nil;
                    } else if (prev->blktype() == ASTBlock::BLK_EXCEPT) {
                        if (offs == 0) {
                            prev = nil;
                            continue;
                        }

                        if (push) {
                            stack_hist.push(stack);
                        }
                        PycRef<ASTBlock> next = new ASTCondBlock(ASTBlock::BLK_EXCEPT, pos+offs, NULL, false);
                        next->init();

                        blocks.push(next.cast<ASTBlock>());
                        prev = nil;
                    } else if (prev->blktype() == ASTBlock::BLK_ELSE) {
                        /* Special case */
                        prev = nxscriptpp_checked_block_top(blocks);
                        if (!push) {
                            stack = stack_hist.top();
                            stack_hist.pop();
                        }
                        push = false;

                        // A zero-distance close of an alternate does not
                        // unwind its surrounding loop's VM block.
                        if (prev->blktype() == ASTBlock::BLK_MAIN ||
                            (mod->verCompare(2, 7) == 0 && offs == 0 && prev->end() > pos &&
                             (prev->blktype() == ASTBlock::BLK_FOR || prev->blktype() == ASTBlock::BLK_WHILE))) {
                            prev = nil;
                        }
                    } else if (prev->blktype() == ASTBlock::BLK_TRY
                            && prev->end() < pos+offs) {
                        /* Need to add an except/finally block */
                        if (!stack_hist.empty()) {
                            stack = stack_hist.top();
                            stack_hist.pop();
                        }

                        if (nxscriptpp_checked_block_top(blocks)->blktype() == ASTBlock::BLK_CONTAINER) {
                            PycRef<ASTContainerBlock> cont = nxscriptpp_checked_block_top(blocks).cast<ASTContainerBlock>();
                            if (cont->hasExcept()) {
                                if (push) {
                                    stack_hist.push(stack);
                                }

                                PycRef<ASTBlock> except = new ASTCondBlock(ASTBlock::BLK_EXCEPT, pos+offs, NULL, false);
                                except->init();
                                blocks.push(except);
                            }
                        } else {
                            fprintf(stderr, "Something TERRIBLE happened!!\n");
                        }
                        prev = nil;
                    } else {
                        prev = nil;
                    }

                } while (prev != nil);

                if (!blocks.empty()) {
                    curblock = nxscriptpp_checked_block_top(blocks);
                    // A handler that encloses this jump retains its boundary.
                    // New handler blocks above already have their own targets.
                    if (mod->verCompare(2, 7) != 0 && curblock->blktype() == ASTBlock::BLK_EXCEPT)
                        curblock->setEnd(pos+offs);
                }
            }
            break;
        case Pyc::LIST_APPEND:
        case Pyc::LIST_APPEND_A:
            {
                PycRef<ASTNode> value = stack.top();
                stack.pop();

                PycRef<ASTNode> list = stack.top();


                if (curblock->blktype() == ASTBlock::BLK_FOR
                        && curblock.cast<ASTIterBlock>()->isComprehension()) {
                    stack.pop();
                    stack.push(new ASTComprehension(value));
                } else {
                    stack.push(new ASTSubscr(list, value)); /* Total hack */
                }
            }
            break;
        case Pyc::MAP_ADD_A:
            {
                if (!dict_comprehension || generator || curblock->blktype() != ASTBlock::BLK_FOR ||
                    !curblock.cast<ASTIterBlock>()->isComprehension() || operand <= 1 ||
                    static_cast<std::size_t>(operand) != blocks.size() || stack.get_size() != 3 ||
                    stack.top(3).type() != ASTNode::NODE_MAP || !stack.top(3).cast<ASTMap>()->values().empty())
                    throw std::runtime_error("unsupported dict comprehension insertion");
                // CPython 2.7 evaluates the value first, then the key.
                auto key = StackPopTop(stack);
                auto value = StackPopTop(stack);
                stack.pop();
                generator = new ASTComprehension(value, false, true);
                generator->set_key(key);
                stack.push(generator.cast<ASTNode>());
            }
            break;
        case Pyc::SET_ADD_A:
            {
                if (!set_comprehension || generator || curblock->blktype() != ASTBlock::BLK_FOR ||
                    !curblock.cast<ASTIterBlock>()->isComprehension() || operand <= 1 ||
                    static_cast<std::size_t>(operand) != blocks.size() || stack.get_size() != 2 ||
                    stack.top(2).type() != ASTNode::NODE_SET || !stack.top(2).cast<ASTSet>()->values().empty())
                    throw std::runtime_error("unsupported set comprehension insertion");
                auto value = StackPopTop(stack);
                stack.pop();
                generator = new ASTComprehension(value, false, true);
                stack.push(generator.cast<ASTNode>());
            }
            break;
        case Pyc::SET_UPDATE_A:
            {
                PycRef<ASTNode> rhs = stack.top();
                stack.pop();
                PycRef<ASTSet> lhs = stack.top().cast<ASTSet>();
                stack.pop();

                if (rhs.type() != ASTNode::NODE_OBJECT) {
                    fprintf(stderr, "Unsupported argument found for SET_UPDATE\n");
                    break;
                }

                // I've only ever seen this be a TYPE_FROZENSET, but let's be careful...
                PycRef<PycObject> obj = rhs.cast<ASTObject>()->object();
                if (obj->type() != PycObject::TYPE_FROZENSET) {
                    fprintf(stderr, "Unsupported argument type found for SET_UPDATE\n");
                    break;
                }

                ASTSet::value_t result = lhs->values();
                for (const auto& it : obj.cast<PycSet>()->values()) {
                    result.push_back(new ASTObject(it));
                }

                stack.push(new ASTSet(result));
            }
            break;
        case Pyc::LIST_EXTEND_A:
            {
                PycRef<ASTNode> rhs = stack.top();
                stack.pop();
                PycRef<ASTList> lhs = stack.top().cast<ASTList>();
                stack.pop();

                if (rhs.type() != ASTNode::NODE_OBJECT) {
                    fprintf(stderr, "Unsupported argument found for LIST_EXTEND\n");
                    break;
                }

                // I've only ever seen this be a SMALL_TUPLE, but let's be careful...
                PycRef<PycObject> obj = rhs.cast<ASTObject>()->object();
                if (obj->type() != PycObject::TYPE_TUPLE && obj->type() != PycObject::TYPE_SMALL_TUPLE) {
                    fprintf(stderr, "Unsupported argument type found for LIST_EXTEND\n");
                    break;
                }

                ASTList::value_t result = lhs->values();
                for (const auto& it : obj.cast<PycTuple>()->values()) {
                    result.push_back(new ASTObject(it));
                }

                stack.push(new ASTList(result));
            }
            break;
        case Pyc::LOAD_ATTR_A:
            {
                PycRef<ASTNode> name = stack.top();
                if (name.type() != ASTNode::NODE_IMPORT) {
                    stack.pop();

                    if (mod->verCompare(3, 12) >= 0) {
                        if (operand & 1) {
                            /* Changed in version 3.12:
                            If the low bit of name is set, then a NULL or self is pushed to the stack
                            before the attribute or unbound method respectively. */
                            stack.push(nullptr);
                        }
                        operand >>= 1;
                    }

                    stack.push(new ASTBinary(name, new ASTName(code->getName(operand)), ASTBinary::BIN_ATTR));
                } else if (mod->verCompare(2, 7) == 0) {
                    name.cast<ASTImport>()->mark_dotted_alias();
                }
            }
            break;
        case Pyc::LOAD_BUILD_CLASS:
            stack.push(new ASTLoadBuildClass(new PycObject()));
            break;
        case Pyc::LOAD_CLOSURE_A:
            if (mod->majorVer() == 2 && mod->minorVer() == 7)
                stack.push(new ASTName(code->getCellVar(mod, operand)));
            break;
        case Pyc::LOAD_CONST_A:
            {
                PycRef<ASTObject> t_ob = new ASTObject(code->getConst(operand));

                if ((t_ob->object().type() == PycObject::TYPE_TUPLE ||
                        t_ob->object().type() == PycObject::TYPE_SMALL_TUPLE) &&
                        !t_ob->object().cast<PycTuple>()->values().size()) {
                    ASTTuple::value_t values;
                    stack.push(new ASTTuple(values));
                } else if (t_ob->object().type() == PycObject::TYPE_NONE) {
                    // Distinguish a discarded literal from synthetic empty stack entries.
                    auto following = source;
                    int next = Pyc::NOP, arg, after = pos;
                    if (mod->verCompare(2, 7) == 0 && !following.atEof())
                        bc_next(following, mod, next, arg, after);
                    stack.push(next == Pyc::POP_TOP ? t_ob.cast<ASTNode>() : nullptr);
                } else {
                    stack.push(t_ob.cast<ASTNode>());
                }
            }
            break;
        case Pyc::LOAD_DEREF_A:
        case Pyc::LOAD_CLASSDEREF_A:
            stack.push(new ASTName(code->getCellVar(mod, operand)));
            break;
        case Pyc::LOAD_FAST_A:
            if (mod->verCompare(1, 3) < 0)
                stack.push(new ASTName(code->getName(operand)));
            else
                if (hidden_comprehension && operand == 0) {
                    if (++outer_loads != 1)
                        throw std::runtime_error("reused generator outer iterator");
                    stack.push(outer_iter);
                } else {
                    stack.push(new ASTName(code->getLocal(operand)));
                }
            break;
        case Pyc::LOAD_FAST_LOAD_FAST_A:
            stack.push(new ASTName(code->getLocal(operand >> 4)));
            stack.push(new ASTName(code->getLocal(operand & 0xF)));
            break;
        case Pyc::LOAD_GLOBAL_A:
            if (mod->verCompare(3, 11) >= 0) {
                // Loads the global named co_names[namei>>1] onto the stack.
                if (operand & 1) {
                    /* Changed in version 3.11: 
                    If the low bit of "NAMEI" (operand) is set, 
                    then a NULL is pushed to the stack before the global variable. */
                    stack.push(nullptr);
                }
                operand >>= 1;
            }
            if (mod->verCompare(2, 7) == 0 && !(code->flags() & PycCode::CO_OPTIMIZED) &&
                !code->name()->isEqual("<lambda>"))
                code->markGlobal(code->getName(operand));
            stack.push(new ASTName(code->getName(operand)));
            break;
        case Pyc::LOAD_LOCALS:
            stack.push(new ASTNode(ASTNode::NODE_LOCALS));
            break;
        case Pyc::STORE_LOCALS:
            stack.pop();
            break;
        case Pyc::LOAD_METHOD_A:
            {
                // Behave like LOAD_ATTR
                PycRef<ASTNode> name = stack.top();
                stack.pop();
                stack.push(new ASTBinary(name, new ASTName(code->getName(operand)), ASTBinary::BIN_ATTR));
            }
            break;
        case Pyc::LOAD_NAME_A:
            stack.push(new ASTName(code->getName(operand)));
            break;
        case Pyc::MAKE_CLOSURE_A:
        case Pyc::MAKE_FUNCTION_A:
            {
                PycRef<ASTNode> fun_code = stack.top();
                stack.pop();

                /* Test for the qualified name of the function (at TOS) */
                int tos_type = fun_code.cast<ASTObject>()->object().type();
                if (tos_type != PycObject::TYPE_CODE &&
                    tos_type != PycObject::TYPE_CODE2) {
                    fun_code = stack.top();
                    stack.pop();
                }

                // nxscriptpp: Python 2.7 closure stack; cells precede defaults.
                if (mod->majorVer() == 2 && mod->minorVer() == 7 && opcode == Pyc::MAKE_CLOSURE_A) {
                    auto cells = stack.top();
                    if (!cells || cells->type() != ASTNode::NODE_TUPLE)
                        throw std::runtime_error("invalid Python 2.7 closure tuple");
                    auto child = fun_code.cast<ASTObject>()->object().cast<PycCode>();
                    const auto& values = cells.cast<ASTTuple>()->values();
                    if (values.size() != static_cast<size_t>(child->freeVars()->size()))
                        throw std::runtime_error("invalid Python 2.7 closure count");
                    for (size_t i = 0; i < values.size(); ++i)
                        if (!values[i] || values[i]->type() != ASTNode::NODE_NAME ||
                            values[i].cast<ASTName>()->name()->strValue() != child->freeVars()->get(i).cast<PycString>()->strValue())
                            throw std::runtime_error("unsupported Python 2.7 closure binding");
                    stack.pop();
                }
                ASTFunction::defarg_t defArgs, kwDefArgs;
                const int defCount = operand & 0xFF;
                const int kwDefCount = (operand >> 8) & 0xFF;
                for (int i = 0; i < defCount; ++i) {
                    defArgs.push_front(stack.top());
                    stack.pop();
                }
                for (int i = 0; i < kwDefCount; ++i) {
                    kwDefArgs.push_front(stack.top());
                    stack.pop();
                }
                stack.push(new ASTFunction(fun_code, defArgs, kwDefArgs));
            }
            break;
        case Pyc::NOP:
            break;
        case Pyc::POP_BLOCK:
            {
                if (mod->verCompare(2, 7) == 0 &&
                    (is_conditional_suite(curblock) || curblock->blktype() == ASTBlock::BLK_ELSE)) {
                    auto enclosing = blocks;
                    std::size_t open_suites = 0;
                    std::size_t snapshots = 0;
                    bool completed_exception_else = false;
                    bool closes_finally = false;
                    while (is_conditional_suite(enclosing.top()) ||
                           enclosing.top()->blktype() == ASTBlock::BLK_ELSE) {
                        const auto suite = enclosing.top();
                        enclosing.pop();
                        ++open_suites;
                        ++snapshots;
                        if (suite->blktype() == ASTBlock::BLK_ELSE && suite->end() == curpos &&
                            !suite->is_value_alternate()) {
                            const auto handler = enclosing.top().try_cast<ASTContainerBlock>();
                            if (handler && handler->hasExcept() && !handler->hasFinally()) {
                                enclosing.pop();
                                ++open_suites;
                                completed_exception_else = true;
                            } else if (handler && handler->hasFinally() && !source.atEof()) {
                                auto probe = source;
                                int next, arg, after = pos;
                                bc_next(probe, mod, next, arg, after);
                                if (next == Pyc::LOAD_CONST_A && after == handler->finally() &&
                                    code->getConst(arg) == Pyc_None) {
                                    // The outer else owns this POP_BLOCK.
                                    // Only complete the inner source suites here.
                                    --open_suites;
                                    --snapshots;
                                    closes_finally = true;
                                    break;
                                }
                            }
                        }
                    }
                    const auto owner = enclosing.top();
                    const bool closes_for = owner->blktype() == ASTBlock::BLK_FOR &&
                        owner.cast<ASTIterBlock>()->exhaustion() == curpos;
                    const bool closes_while = owner->blktype() == ASTBlock::BLK_WHILE &&
                        owner->end() == curpos && !owner.cast<ASTCondBlock>()->is_unconditional_loop();
                    bool closes_try = false;
                    if (owner->blktype() == ASTBlock::BLK_TRY && enclosing.size() > 1 && !source.atEof()) {
                        enclosing.pop();
                        const auto container = enclosing.top().try_cast<ASTContainerBlock>();
                        if (container) {
                            auto probe = source;
                            int after = pos, next, arg;
                            bc_next(probe, mod, next, arg, after);
                            const bool handler_jump = next == Pyc::JUMP_FORWARD_A || next == Pyc::JUMP_ABSOLUTE_A;
                            closes_try = (container->hasExcept() && handler_jump && after == container->except()) ||
                                (container->hasFinally() && !container->hasExcept() &&
                                 next == Pyc::LOAD_CONST_A && after == container->finally() && code->getConst(arg) == Pyc_None);
                        }
                    }
                    // Only real VM blocks consume POP_BLOCK. Finish any
                    // parser-only suites whose enclosing block exits here.
                    if ((closes_try || closes_finally ||
                         (!completed_exception_else && (closes_for || closes_while))) &&
                        stack_hist.size() >= snapshots) {
                        for (; open_suites > 0; --open_suites) {
                            const auto suite = curblock;
                            blocks.pop();
                            curblock = blocks.top();
                            if (suite->blktype() != ASTBlock::BLK_CONTAINER) {
                                stack = stack_hist.top();
                                stack_hist.pop();
                            }
                            if (suite->blktype() != ASTBlock::BLK_ELSE || suite->size() != 0)
                                curblock->append(suite.cast<ASTNode>());
                        }
                    }
                }
                if (curblock->blktype() == ASTBlock::BLK_CONTAINER ||
                        curblock->blktype() == ASTBlock::BLK_FINALLY) {
                    /* These should only be popped by an END_FINALLY */
                    break;
                }

                if (curblock->blktype() == ASTBlock::BLK_WITH) {
                    // This should only be popped by a WITH_CLEANUP
                    break;
                }

                if (curblock->size() && curblock->nodes().back().type() == ASTNode::NODE_KEYWORD) {
                    const auto word = curblock->nodes().back().cast<ASTKeyword>()->key();
                    const bool explicit_exit = mod->verCompare(2, 7) == 0 &&
                        (word == ASTKeyword::KW_BREAK ||
                         (word == ASTKeyword::KW_CONTINUE && curblock->blktype() == ASTBlock::BLK_TRY));
                    if (!explicit_exit)
                        curblock->removeLast();
                }

                if (curblock->blktype() == ASTBlock::BLK_IF
                        || curblock->blktype() == ASTBlock::BLK_ELIF
                        || curblock->blktype() == ASTBlock::BLK_ELSE
                        || curblock->blktype() == ASTBlock::BLK_TRY
                        || curblock->blktype() == ASTBlock::BLK_EXCEPT
                        || curblock->blktype() == ASTBlock::BLK_FINALLY) {
                    if (!stack_hist.empty()) {
                        stack = stack_hist.top();
                        stack_hist.pop();
                    } else {
                        fprintf(stderr, "Warning: Stack history is empty, something wrong might have happened\n");
                    }
                }
                PycRef<ASTBlock> tmp = curblock;
                nxscriptpp_checked_block_pop(blocks);

                if (!blocks.empty())
                    curblock = nxscriptpp_checked_block_top(blocks);

                if (!(tmp->blktype() == ASTBlock::BLK_ELSE
                        && tmp->nodes().size() == 0)) {
                    curblock->append(tmp.cast<ASTNode>());
                }

                if (mod->verCompare(2, 7) == 0 && tmp->blktype() == ASTBlock::BLK_WHILE &&
                    tmp.cast<ASTCondBlock>()->get_join() > pos) {
                    stack_hist.push(stack);
                    PycRef<ASTBlock> alternate = new ASTBlock(ASTBlock::BLK_ELSE, tmp.cast<ASTCondBlock>()->get_join());
                    alternate->init();
                    blocks.push(alternate);
                    curblock = alternate;
                }
                bool loop_has_else = tmp->blktype() == ASTBlock::BLK_FOR && tmp->end() >= pos;
                if (mod->verCompare(2, 7) == 0 && loop_has_else && tmp->end() > pos &&
                    tmp->end() <= code->code()->length() - 3 && !source.atEof()) {
                    auto probe = source;
                    int after = pos, next, target;
                    bc_next(probe, mod, next, target, after);
                    if (next == Pyc::JUMP_ABSOLUTE_A) {
                        const auto bytes = code->code();
                        const auto* end = reinterpret_cast<const unsigned char*>(bytes->value() + tmp->end());
                        const int head = end[1] | (int(end[2]) << 8);
                        if (Pyc::ByteToOpcode(2, 7, end[0]) == Pyc::JUMP_ABSOLUTE_A && head < pos &&
                            threads_to_loop_head(*code, mod, target, head)) {
                            auto owners = blocks;
                            while (owners.size() > 1 && (is_conditional_suite(owners.top()) ||
                                   owners.top()->blktype() == ASTBlock::BLK_ELSE))
                                owners.pop();
                            const auto outer = owners.top();
                            const bool is_outer_iteration = (outer->blktype() == ASTBlock::BLK_FOR &&
                                outer.cast<ASTIterBlock>()->start() == head) ||
                                (outer->blktype() == ASTBlock::BLK_WHILE &&
                                 outer.cast<ASTCondBlock>()->get_loop_start() == head);
                            // Exhaustion and the setup target both return to
                            // the enclosing loop, with no loop-else body.
                            if (is_outer_iteration || (target == head && line_start_at(pos) != pos))
                                loop_has_else = false;
                            if (is_outer_iteration)
                                exhausted_loop_separator = pos;
                        }
                    }
                }
                if (loop_has_else) {
                    stack_hist.push(stack);

                    PycRef<ASTBlock> blkelse = new ASTBlock(ASTBlock::BLK_ELSE, tmp->end());
                    if (mod->verCompare(2, 7) == 0)
                        blkelse->init();
                    blocks.push(blkelse);
                    curblock = nxscriptpp_checked_block_top(blocks);
                }

                if (curblock->blktype() == ASTBlock::BLK_TRY
                        && tmp->blktype() != ASTBlock::BLK_FOR
                        && tmp->blktype() != ASTBlock::BLK_ASYNCFOR
                        && tmp->blktype() != ASTBlock::BLK_WHILE) {
                    stack = stack_hist.top();
                    stack_hist.pop();

                    tmp = curblock;
                    nxscriptpp_checked_block_pop(blocks);
                    curblock = nxscriptpp_checked_block_top(blocks);

                    if (!(tmp->blktype() == ASTBlock::BLK_ELSE
                            && tmp->nodes().size() == 0)) {
                        curblock->append(tmp.cast<ASTNode>());
                    }
                }

                if (curblock->blktype() == ASTBlock::BLK_CONTAINER) {
                    PycRef<ASTContainerBlock> cont = curblock.cast<ASTContainerBlock>();

                    if (tmp->blktype() == ASTBlock::BLK_ELSE && !cont->hasFinally()) {

                        /* Pop the container */
                        nxscriptpp_checked_block_pop(blocks);
                        curblock = nxscriptpp_checked_block_top(blocks);
                        curblock->append(cont.cast<ASTNode>());

                    } else if ((tmp->blktype() == ASTBlock::BLK_ELSE && cont->hasFinally())
                            || (tmp->blktype() == ASTBlock::BLK_TRY && !cont->hasExcept())) {

                        /* Add the finally block */
                        stack_hist.push(stack);

                        PycRef<ASTBlock> final = new ASTBlock(ASTBlock::BLK_FINALLY, 0, true);
                        blocks.push(final);
                        curblock = nxscriptpp_checked_block_top(blocks);
                    }
                }

                if ((curblock->blktype() == ASTBlock::BLK_FOR || curblock->blktype() == ASTBlock::BLK_ASYNCFOR)
                        && curblock->end() == pos) {
                    nxscriptpp_checked_block_pop(blocks);
                    nxscriptpp_checked_block_top(blocks)->append(curblock.cast<ASTNode>());
                    curblock = nxscriptpp_checked_block_top(blocks);
                }
            }
            break;
        case Pyc::POP_EXCEPT:
            /* Do nothing. */
            break;
        case Pyc::PUSH_EXC_INFO:
            /* Python 3.11+: pushes exception info tuple. We ignore here to keep decompilation going. */
            break;
        case Pyc::CHECK_EXC_MATCH:
            {
                /* Python 3.11+: compares exception against handler type. */
                PycRef<ASTNode> right = stack.top();
                stack.pop();
                PycRef<ASTNode> left = stack.top();
                stack.pop();
                stack.push(new ASTCompare(left, right, ASTCompare::CMP_EXCEPTION));
            }
            break;
        case Pyc::END_FOR:
            {
                stack.pop();

                if ((opcode == Pyc::END_FOR) && (mod->majorVer() == 3) && (mod->minorVer() == 12)) {
                    // one additional pop for python 3.12
                    stack.pop();
                }

                // end for loop here
                /* TODO : Ensure that FOR loop ends here. 
                   Due to CACHE instructions at play, the end indicated in
                   the for loop by pycdas is not correct, it is off by
                   some small amount. */
                if (curblock->blktype() == ASTBlock::BLK_FOR) {
                    PycRef<ASTBlock> prev = nxscriptpp_checked_block_top(blocks);
                    nxscriptpp_checked_block_pop(blocks);

                    curblock = nxscriptpp_checked_block_top(blocks);
                    curblock->append(prev.cast<ASTNode>());
                }
                else {
                    fprintf(stderr, "Wrong block type %i for END_FOR\n", curblock->blktype());
                }
            }
            break;
        case Pyc::POP_TOP:
            {
                PycRef<ASTNode> value = stack.top();
                stack.pop();
                if (mod->verCompare(2, 7) == 0 && curblock->blktype() == ASTBlock::BLK_EXCEPT) {
                    const auto handler = curblock.cast<ASTCondBlock>();
                    if (curpos == handler->get_handler_entry()) {
                        handler->expect_binding(true);
                        break;
                    }
                    if (handler->expects_binding()) {
                        handler->expect_binding(false);
                        break;
                    }
                }

                if (!curblock->inited()) {
                    if (curblock->blktype() == ASTBlock::BLK_WITH) {
                        curblock.cast<ASTWithBlock>()->setExpr(value);
                    } else {
                        curblock->init();
                    }
                    break;
                } else if (value == nullptr || value->processed()) {
                    break;
                }

                curblock->append(value);

                if (curblock->blktype() == ASTBlock::BLK_FOR
                        && curblock.cast<ASTIterBlock>()->isComprehension()) {
                    /* This relies on some really uncertain logic...
                     * If it's a comprehension, the only POP_TOP should be
                     * a call to append the iter to the list.
                     */
                    if (value.type() == ASTNode::NODE_CALL) {
                        auto& pparams = value.cast<ASTCall>()->pparams();
                        if (!pparams.empty()) {
                            PycRef<ASTNode> res = pparams.front();
                            stack.push(new ASTComprehension(res));
                        }
                    }
                }
            }
            break;
        case Pyc::PRINT_ITEM:
            {
                PycRef<ASTPrint> printNode;
                if (curblock->size() > 0 && curblock->nodes().back().type() == ASTNode::NODE_PRINT)
                    printNode = curblock->nodes().back().try_cast<ASTPrint>();
                if (printNode && !printNode->get_redirected() && !printNode->eol())
                    printNode->add(stack.top());
                else
                    curblock->append(new ASTPrint(stack.top()));
                stack.pop();
            }
            break;
        case Pyc::PRINT_ITEM_TO:
            {
                PycRef<ASTNode> stream = stack.top();
                stack.pop();

                PycRef<ASTPrint> printNode;
                if (curblock->size() > 0 && curblock->nodes().back().type() == ASTNode::NODE_PRINT)
                    printNode = curblock->nodes().back().try_cast<ASTPrint>();
                if (printNode && printNode->get_redirected() && printNode->stream() == stream && !printNode->eol())
                    printNode->add(stack.top());
                else
                    curblock->append(new ASTPrint(stack.top(), stream, true));
                stack.pop();
                if (stream)
                    stream->setProcessed();
            }
            break;
        case Pyc::PRINT_NEWLINE:
            {
                PycRef<ASTPrint> printNode;
                if (curblock->size() > 0 && curblock->nodes().back().type() == ASTNode::NODE_PRINT)
                    printNode = curblock->nodes().back().try_cast<ASTPrint>();
                if (printNode && !printNode->get_redirected() && !printNode->eol())
                    printNode->setEol(true);
                else
                    curblock->append(new ASTPrint(nullptr, nullptr, false, true));
                stack.pop();
            }
            break;
        case Pyc::PRINT_NEWLINE_TO:
            {
                PycRef<ASTNode> stream = stack.top();
                stack.pop();

                PycRef<ASTPrint> printNode;
                if (curblock->size() > 0 && curblock->nodes().back().type() == ASTNode::NODE_PRINT)
                    printNode = curblock->nodes().back().try_cast<ASTPrint>();
                if (printNode && printNode->get_redirected() && printNode->stream() == stream && !printNode->eol())
                    printNode->setEol(true);
                else
                    curblock->append(new ASTPrint(nullptr, stream, true, true));
                stack.pop();
                if (stream)
                    stream->setProcessed();
            }
            break;
        case Pyc::RAISE_VARARGS_A:
            {
                ASTRaise::param_t paramList;
                for (int i = 0; i < operand; i++) {
                    paramList.push_front(stack.top());
                    stack.pop();
                }
                bool assertion_end = curblock->end() == pos;
                if (!assertion_end && mod->verCompare(2, 7) == 0 && curblock->end() == pos + 3 &&
                    curblock->blktype() == ASTBlock::BLK_IF && curblock.cast<ASTCondBlock>()->negative() &&
                    blocks.size() > 2 && !source.atEof()) {
                    auto probe = source;
                    int at = pos, next, arg;
                    bc_next(probe, mod, next, arg, at);
                    if (next == Pyc::JUMP_FORWARD_A && arg == 0 && at == curblock->end()) {
                        blocks.pop();
                        const auto parent = blocks.top();
                        blocks.push(curblock);
                        assertion_end = parent->blktype() == ASTBlock::BLK_IF && parent->end() == at;
                    }
                }
                if (mod->verCompare(2, 7) == 0 && operand == 1 && curblock->blktype() == ASTBlock::BLK_IF &&
                    curblock->size() == 0 && assertion_end && !stack_hist.empty()) {
                    const auto raised = paramList.front();
                    auto constructor = raised;
                    const auto call = raised.try_cast<ASTCall>();
                    if (call && call->pparams().size() == 1 && call->kwparams().empty() && !call->hasVar() && !call->hasKW())
                        constructor = call->func();
                    if (constructor.type() == ASTNode::NODE_NAME && constructor.cast<ASTName>()->name()->isEqual("AssertionError")) {
                        const auto branch = curblock.cast<ASTCondBlock>();
                        auto condition = branch->negative() ? branch->cond() : negate_test(branch->cond());
                        stack = stack_hist.top();
                        stack_hist.pop();
                        nxscriptpp_checked_block_pop(blocks);
                        curblock = nxscriptpp_checked_block_top(blocks);

                        // An outer test may jump directly to the assertion's
                        // failure body instead of proceeding to the next test.
                        if (curblock->blktype() == ASTBlock::BLK_IF && curblock->size() == 0 &&
                            curblock->inited() == ASTCondBlock::PRE_POPPED &&
                            curblock->end() == branch->get_body_start() && !stack_hist.empty()) {
                            const auto outer = curblock.cast<ASTCondBlock>();
                            const auto left = outer->negative() ? negate_test(outer->cond()) : outer->cond();
                            condition = new ASTBinary(left, condition, ASTBinary::BIN_LOG_AND);
                            stack = stack_hist.top();
                            stack_hist.pop();
                            nxscriptpp_checked_block_pop(blocks);
                            curblock = nxscriptpp_checked_block_top(blocks);
                        }

                        curblock->append(new ASTAssert(condition, call != nullptr, call ? call->pparams().front() : nullptr));
                        break;
                    }
                }
                curblock->append(new ASTRaise(paramList));

                if (mod->verCompare(2, 7) == 0 && curblock->blktype() == ASTBlock::BLK_EXCEPT &&
                    !source.atEof()) {
                    const int mismatch = curblock.cast<ASTCondBlock>()->get_handler_mismatch();
                    const bool next_handler = mismatch > pos && begins_handler(mismatch);
                    if (mismatch > pos && (next_handler || ends_handlers(mismatch))) {
                        auto probe = source;
                        int after = pos, next, arg;
                        bc_next(probe, mod, next, arg, after);
                        const auto is_jump = [](int op) {
                            return op == Pyc::JUMP_ABSOLUTE_A || op == Pyc::JUMP_FORWARD_A;
                        };
                        if (!is_jump(next) && is_unentered_region(*code, mod, pos, mismatch))
                            break;
                        if (is_jump(next) && next_handler) {
                            const bool multiple_jumps = after < mismatch;
                            while (after < mismatch && !probe.atEof() && is_jump(next))
                                bc_next(probe, mod, next, arg, after);
                            if (after == mismatch && is_jump(next) &&
                                is_unentered_region(*code, mod, pos, mismatch) &&
                                (!multiple_jumps || mod->render_explicit_continue())) {
                                // Unreachable exits must leave the next
                                // exception match intact.
                                source = probe;
                                pos = after;
                            }
                        }
                    }
                }

                if ((curblock->blktype() == ASTBlock::BLK_IF
                        || curblock->blktype() == ASTBlock::BLK_ELSE
                        || (mod->verCompare(2, 7) == 0 &&
                            curblock->blktype() == ASTBlock::BLK_EXCEPT))
                        && stack_hist.size()
                        && mod->verCompare(2, 6) >= 0
                        && (mod->verCompare(2, 7) != 0 ||
                            curblock->blktype() == ASTBlock::BLK_EXCEPT)) {
                    stack = stack_hist.top();
                    stack_hist.pop();

                    PycRef<ASTBlock> prev = curblock;
                    nxscriptpp_checked_block_pop(blocks);
                    curblock = nxscriptpp_checked_block_top(blocks);
                    curblock->append(prev.cast<ASTNode>());
                }
            }
            break;
        case Pyc::RERAISE:
        case Pyc::RERAISE_A:
            /* Python 3.11 cleanup opcode. */
            break;
        case Pyc::RETURN_VALUE:
        case Pyc::INSTRUMENTED_RETURN_VALUE_A:
            {
                if (mod->verCompare(2, 7) == 0 && curblock->blktype() == ASTBlock::BLK_IF &&
                    curblock->size() == 0 && curblock->end() == pos &&
                    !value_conditions.empty() && !stack_hist.empty()) {
                    const auto& value = value_conditions.back();
                    bool in_short_circuit_arm = value.owner == curblock;
                    if (!in_short_circuit_arm && blocks.size() > 1) {
                        blocks.pop();
                        const auto parent = blocks.top();
                        blocks.push(curblock);
                        // The short-circuit's right operand can itself be
                        // a conditional expression with an inlined return.
                        in_short_circuit_arm = value.owner == parent &&
                            value.stack_base == stack_hist.top().get_size() &&
                            stack.get_size() == value.stack_base + 1;
                    }
                    const int join = value.end;
                    PycBuffer target(code->code()->value() + join, code->code()->length() - join);
                    int next, unused, after = join;
                    bc_next(target, mod, next, unused, after);
                    if (in_short_circuit_arm && next == Pyc::RETURN_VALUE && target.atEof()) {
                        while (!value_conditions.empty() && value_conditions.back().end == join &&
                               value_conditions.back().owner == curblock)
                            finish_value_condition();
                        const auto branch = curblock;
                        stack_hist.pop();
                        nxscriptpp_checked_block_pop(blocks);
                        curblock = nxscriptpp_checked_block_top(blocks);
                        curblock->append(branch.cast<ASTNode>());
                        stack_hist.push(stack);
                        curblock = new ASTBlock(ASTBlock::BLK_ELSE, join);
                        curblock->mark_value_alternate();
                        curblock->init(ASTCondBlock::PRE_POPPED);
                        blocks.push(curblock);
                        break;
                    }
                }
                PycRef<ASTNode> value = stack.top();
                stack.pop();
                curblock->append(new ASTReturn(value));

                if (mod->verCompare(2, 7) == 0 && curblock->blktype() == ASTBlock::BLK_EXCEPT) {
                    const auto handler = curblock.cast<ASTCondBlock>();
                    const int boundary = handler->get_handler_mismatch();
                    if (boundary > pos + 3 && ends_handlers(boundary) &&
                        is_unentered_region(*code, mod, pos, boundary - 3)) {
                        PycBuffer tail(code->code()->value() + boundary - 3, 3);
                        int at = boundary - 3, jump, arg;
                        bc_next(tail, mod, jump, arg, at);
                        if (jump == Pyc::JUMP_FORWARD_A && at == boundary && arg == 1) {
                            // A return does not move unreachable statements
                            // outside the handler's compiler-generated exit.
                            break;
                        }
                    }
                }

                if (mod->verCompare(2, 7) == 0 && curblock->blktype() == ASTBlock::BLK_ELSE &&
                    !curblock->is_value_alternate() && curblock->end() > pos && !source.atEof()) {
                    auto probe = source;
                    int next, arg, after = pos;
                    bc_next(probe, mod, next, arg, after);
                    if ((next == Pyc::JUMP_FORWARD_A || next == Pyc::JUMP_ABSOLUTE_A) &&
                        after == curblock->end() && blocks.size() >= 4) {
                        const int64_t target = next == Pyc::JUMP_FORWARD_A ? int64_t(after) + arg : arg;
                        auto enclosing = blocks;
                        enclosing.pop();
                        const auto container = enclosing.top().try_cast<ASTContainerBlock>();
                        enclosing.pop();
                        if (container && container->hasExcept() && !container->hasFinally() &&
                            is_conditional_suite(enclosing.top()) && enclosing.top()->end() == target &&
                            (target == after || zero_separator(after, target)))
                            break;
                    }
                    if (next != Pyc::JUMP_FORWARD_A && next != Pyc::JUMP_ABSOLUTE_A &&
                        is_unentered_region(*code, mod, pos, curblock->end()))
                        break;
                }
                if (mod->verCompare(2, 7) == 0 && is_conditional_suite(curblock) &&
                    curblock->end() > pos + 3 && curblock->end() <= code->code()->length() && !source.atEof()) {
                    auto probe = source;
                    int next, arg, after = pos;
                    bc_next(probe, mod, next, arg, after);
                    const auto* separator = reinterpret_cast<const unsigned char*>(
                        code->code()->value() + curblock->end() - 3);
                    const auto tail = Pyc::ByteToOpcode(2, 7, separator[0]);
                    if (blocks.size() > 2 && next != Pyc::JUMP_FORWARD_A && next != Pyc::JUMP_ABSOLUTE_A) {
                        auto enclosing = blocks;
                        enclosing.pop();
                        const auto parent = enclosing.top();
                        const int boundary = parent->end();
                        if (is_conditional_suite(parent) && boundary > pos + 6 && boundary < curblock->end()) {
                            PycBuffer separators(code->code()->value() + boundary - 6, 6);
                            int at = boundary - 6, inner_op, inner_target, outer_op, outer_delta;
                            bc_next(separators, mod, inner_op, inner_target, at);
                            if (inner_op == Pyc::JUMP_ABSOLUTE_A && at == boundary - 3 &&
                                inner_target == curblock->end()) {
                                bc_next(separators, mod, outer_op, outer_delta, at);
                                if (outer_op == Pyc::JUMP_FORWARD_A && at == boundary &&
                                    outer_delta == inner_target - boundary &&
                                    is_unentered_region(*code, mod, pos, boundary - 6)) {
                                    // A return may leave a dead inner suite before the
                                    // two jumps that close it and its enclosing guard.
                                    break;
                                }
                            }
                        }
                    }
                    if (next != Pyc::JUMP_FORWARD_A && next != Pyc::JUMP_ABSOLUTE_A &&
                        (tail == Pyc::JUMP_FORWARD_A || tail == Pyc::JUMP_ABSOLUTE_A) &&
                        is_unentered_region(*code, mod, pos, curblock->end())) {
                        // An explicit return can be followed by dead source
                        // in the same arm. Keep that arm until its separator.
                        break;
                    }
                }

                if (mod->verCompare(2, 7) == 0 && is_conditional_suite(curblock) &&
                    curblock->end() > pos && curblock->end() <= code->code()->length() && !source.atEof()) {
                    auto probe = source;
                    int next, arg, after = pos;
                    bc_next(probe, mod, next, arg, after);
                    const int64_t target = next == Pyc::JUMP_FORWARD_A ? int64_t(after) + arg : arg;
                    if (after == curblock->end() && target > after && target <= code->code()->length() &&
                        (next == Pyc::JUMP_FORWARD_A || next == Pyc::JUMP_ABSOLUTE_A)) {
                        // The return ends the true suite. Its dead jump still
                        // separates the live alternate from the outer suite.
                        break;
                    }
                }

                if (mod->verCompare(2, 7) == 0 && is_conditional_suite(curblock) &&
                    curblock->end() < curpos && !source.atEof()) {
                    auto probe = source;
                    int next, arg, after = pos;
                    bc_next(probe, mod, next, arg, after);
                    if (next == Pyc::BREAK_LOOP && !probe.atEof()) {
                        bc_next(probe, mod, next, arg, after);
                        if (next == Pyc::JUMP_ABSOLUTE_A && arg == curblock->end() &&
                            !probe.atEof() && is_unentered_region(*code, mod, pos, after)) {
                            // The break is dead code in a guard whose false path
                            // already returns to the loop head.
                            break;
                        }
                    }
                }

                bool terminal_elif_before_parent_jump = false;
                if (mod->verCompare(2, 7) == 0 && curblock->blktype() == ASTBlock::BLK_ELIF &&
                    curblock->end() > pos && blocks.size() > 2 && !source.atEof()) {
                    auto probe = source;
                    int at = pos, next, arg;
                    bc_next(probe, mod, next, arg, at);
                    const int64_t target = next == Pyc::JUMP_FORWARD_A ? int64_t(at) + arg : arg;
                    if ((next == Pyc::JUMP_FORWARD_A || next == Pyc::JUMP_ABSOLUTE_A) &&
                        target > at && target <= code->code()->length()) {
                        blocks.pop();
                        const auto parent = blocks.top();
                        blocks.push(curblock);
                        const auto join = forward_destination(*code, mod, static_cast<int>(target));
                        terminal_elif_before_parent_jump = join && is_conditional_suite(parent) &&
                            parent->end() == at && forward_destination(*code, mod, curblock->end()) == join;
                    }
                }

                // A terminal elif still has an alternate path before its join.
                if (mod->majorVer() == 2 && mod->minorVer() == 7 &&
                    curblock->blktype() == ASTBlock::BLK_ELIF &&
                    curblock->end() == pos &&
                    curblock.cast<ASTCondBlock>()->get_join() > pos && !stack_hist.empty()) {
                    const int join = curblock.cast<ASTCondBlock>()->get_join();
                    stack = stack_hist.top();
                    stack_hist.pop();
                    const auto branch = curblock;
                    nxscriptpp_checked_block_pop(blocks);
                    curblock = nxscriptpp_checked_block_top(blocks);
                    curblock->append(branch.cast<ASTNode>());
                    stack_hist.push(stack);
                    PycRef<ASTBlock> alternate = new ASTBlock(ASTBlock::BLK_ELSE, join);
                    alternate->init(ASTCondBlock::PRE_POPPED);
                    blocks.push(alternate);
                    curblock = alternate;
                } else if ((curblock->blktype() == ASTBlock::BLK_IF
                        || curblock->blktype() == ASTBlock::BLK_ELSE
                        || terminal_elif_before_parent_jump
                        || (mod->majorVer() == 2 && mod->minorVer() == 7 &&
                            curblock->blktype() == ASTBlock::BLK_EXCEPT))
                        && stack_hist.size()
                        && (mod->verCompare(2, 6) >= 0)) {
                    stack = stack_hist.top();
                    stack_hist.pop();

                    PycRef<ASTBlock> prev = curblock;
                    nxscriptpp_checked_block_pop(blocks);
                    curblock = nxscriptpp_checked_block_top(blocks);
                    curblock->append(prev.cast<ASTNode>());
                    if (mod->verCompare(2, 7) == 0 && prev->blktype() == ASTBlock::BLK_ELSE &&
                        prev->end() == pos) {
                        const auto container = curblock.try_cast<ASTContainerBlock>();
                        if (container && container->hasExcept() && !container->hasFinally()) {
                            blocks.pop();
                            curblock = blocks.top();
                            curblock->append(container.cast<ASTNode>());
                        }
                    }

                    // nxscriptpp: preserve alternate-branch instruction.
                    if (mod->majorVer() == 2 && mod->minorVer() == 7) {
                        if (!source.atEof()) {
                            auto lookahead = source;
                            int next_opcode, next_operand, next_pos = pos;
                            bc_next(lookahead, mod, next_opcode, next_operand, next_pos);
                            const bool forward = next_opcode == Pyc::JUMP_FORWARD_A ||
                                (next_opcode == Pyc::JUMP_ABSOLUTE_A && next_operand >= next_pos);
                            const int64_t target = next_opcode == Pyc::JUMP_FORWARD_A ?
                                int64_t(next_pos) + next_operand : next_operand;
                            bool closes_outer_suite = is_conditional_suite(curblock);
                            if (forward && target > next_pos && curblock->end() == next_pos &&
                                curblock->blktype() == ASTBlock::BLK_ELSE && !curblock->is_value_alternate() &&
                                blocks.size() > 2) {
                                blocks.pop();
                                const auto parent = blocks.top();
                                blocks.push(curblock);
                                closes_outer_suite = is_conditional_suite(parent) && parent->end() == next_pos;
                            }
                            const bool outer_alternate = forward && closes_outer_suite && curblock->end() == next_pos &&
                                (target > next_pos || (target == next_pos && mod->prefer_structured_branch()));
                            bool handler_exit = false;
                            if (forward && curblock->blktype() == ASTBlock::BLK_EXCEPT && !lookahead.atEof()) {
                                int following, unused;
                                int after = next_pos;
                                bc_next(lookahead, mod, following, unused, after);
                                handler_exit = following == Pyc::END_FINALLY && target > after;
                            }
                            if (forward && !outer_alternate && !handler_exit)
                                bc_next(source, mod, opcode, operand, pos);
                        }
                    } else {
                        bc_next(source, mod, opcode, operand, pos);
                    }
                }
            }
            break;
        case Pyc::RETURN_CONST_A:
        case Pyc::INSTRUMENTED_RETURN_CONST_A:
            {
                PycRef<ASTObject> value = new ASTObject(code->getConst(operand));
                curblock->append(new ASTReturn(value.cast<ASTNode>()));
            }
            break;
        case Pyc::ROT_TWO:
            {
                if (recover_rotated_assignment(2))
                    break;
                PycRef<ASTNode> one = stack.top();
                stack.pop();
                if (stack.top().type() == ASTNode::NODE_CHAINSTORE) {
                    stack.pop();
                }
                PycRef<ASTNode> two = stack.top();
                stack.pop();

                stack.push(one);
                stack.push(two);
            }
            break;
        case Pyc::ROT_THREE:
            {
                if (recover_rotated_assignment(3))
                    break;
                PycRef<ASTNode> one = stack.top();
                stack.pop();
                PycRef<ASTNode> two = stack.top();
                stack.pop();
                if (stack.top().type() == ASTNode::NODE_CHAINSTORE) {
                    stack.pop();
                }
                PycRef<ASTNode> three = stack.top();
                stack.pop();
                stack.push(one);
                stack.push(three);
                stack.push(two);
            }
            break;
        case Pyc::ROT_FOUR:
            {
                PycRef<ASTNode> one = stack.top();
                stack.pop();
                PycRef<ASTNode> two = stack.top();
                stack.pop();
                PycRef<ASTNode> three = stack.top();
                stack.pop();
                if (stack.top().type() == ASTNode::NODE_CHAINSTORE) {
                    stack.pop();
                }
                PycRef<ASTNode> four = stack.top();
                stack.pop();
                stack.push(one);
                stack.push(four);
                stack.push(three);
                stack.push(two);
            }
            break;
        case Pyc::SET_LINENO_A:
            // Ignore
            break;
        case Pyc::SETUP_WITH_A:
        case Pyc::WITH_EXCEPT_START:
            {
                PycRef<ASTBlock> withblock = new ASTWithBlock(pos+operand);
                blocks.push(withblock);
                curblock = nxscriptpp_checked_block_top(blocks);
            }
            break;
        case Pyc::BEFORE_WITH:
            /* Python 3.11: setup for with block; ignore. */
            break;
        case Pyc::WITH_CLEANUP:
        case Pyc::WITH_CLEANUP_START:
            {
                // Stack top should be a None. Ignore it.
                PycRef<ASTNode> none = stack.top();
                stack.pop();

                if (none != NULL) {
                    fprintf(stderr, "Something TERRIBLE happened!\n");
                    break;
                }

                if (curblock->blktype() == ASTBlock::BLK_WITH
                        && curblock->end() == curpos) {
                    PycRef<ASTBlock> with = curblock;
                    nxscriptpp_checked_block_pop(blocks);
                    curblock = nxscriptpp_checked_block_top(blocks);
                    curblock->append(with.cast<ASTNode>());
                    if (mod->verCompare(2, 7) == 0 && !source.atEof()) {
                        auto probe = source;
                        int after = pos, next, unused;
                        bc_next(probe, mod, next, unused, after);
                        if (next == Pyc::END_FINALLY) {
                            // This marker belongs to WITH_CLEANUP. The
                            // enclosing try/except is still open.
                            source = probe;
                            pos = after;
                        }
                    }
                }
                else {
                    fprintf(stderr, "Something TERRIBLE happened! No matching with block found for WITH_CLEANUP at %d\n", curpos);
                }
            }
            break;
        case Pyc::WITH_CLEANUP_FINISH:
            /* Ignore this */
            break;
        case Pyc::SETUP_EXCEPT_A:
            {
                if (curblock->blktype() == ASTBlock::BLK_CONTAINER) {
                    curblock.cast<ASTContainerBlock>()->setExcept(pos+operand);
                } else {
                    PycRef<ASTBlock> next = new ASTContainerBlock(0, pos+operand);
                    blocks.push(next.cast<ASTBlock>());
                }

                /* Store the current stack for the except/finally statement(s) */
                stack_hist.push(stack);
                PycRef<ASTBlock> tryblock = new ASTBlock(ASTBlock::BLK_TRY, pos+operand, true);
                blocks.push(tryblock.cast<ASTBlock>());
                curblock = nxscriptpp_checked_block_top(blocks);

                need_try = false;
            }
            break;
        case Pyc::SETUP_FINALLY_A:
            {
                PycRef<ASTBlock> next = new ASTContainerBlock(pos+operand);
                blocks.push(next.cast<ASTBlock>());
                curblock = nxscriptpp_checked_block_top(blocks);

                need_try = true;
            }
            break;
        case Pyc::SETUP_LOOP_A:
            {
                const auto exit = int64_t(pos) + operand;
                if (exit < pos || exit > code->code()->length())
                    throw std::runtime_error("invalid loop setup target");
                const auto unconditioned = mod->verCompare(2, 7) == 0 ?
                    unconditional_loop_end(*code, mod, source, pos, static_cast<int>(exit), curblock) : std::nullopt;
                PycRef<ASTNode> condition;
                if (unconditioned)
                    condition = new ASTObject(new PycInt(1));
                PycRef<ASTCondBlock> next = new ASTCondBlock(ASTBlock::BLK_WHILE,
                    unconditioned.value_or(static_cast<int>(exit)), condition, false);
                if (mod->verCompare(2, 7) == 0)
                    next->set_loop_start(pos);
                if (unconditioned) {
                    next->mark_unconditional_loop();
                    next->init();
                }
                blocks.push(next.cast<ASTBlock>());
                curblock = nxscriptpp_checked_block_top(blocks);
            }
            break;
        case Pyc::SLICE_0:
            {
                PycRef<ASTNode> name = stack.top();
                stack.pop();

                PycRef<ASTNode> slice = new ASTSlice(ASTSlice::SLICE0);
                stack.push(new ASTSubscr(name, slice));
            }
            break;
        case Pyc::SLICE_1:
            {
                PycRef<ASTNode> lower = stack.top();
                stack.pop();
                PycRef<ASTNode> name = stack.top();
                stack.pop();

                PycRef<ASTNode> slice = new ASTSlice(ASTSlice::SLICE1, lower);
                stack.push(new ASTSubscr(name, slice));
            }
            break;
        case Pyc::SLICE_2:
            {
                PycRef<ASTNode> upper = stack.top();
                stack.pop();
                PycRef<ASTNode> name = stack.top();
                stack.pop();

                PycRef<ASTNode> slice = new ASTSlice(ASTSlice::SLICE2, NULL, upper);
                stack.push(new ASTSubscr(name, slice));
            }
            break;
        case Pyc::SLICE_3:
            {
                PycRef<ASTNode> upper = stack.top();
                stack.pop();
                PycRef<ASTNode> lower = stack.top();
                stack.pop();
                PycRef<ASTNode> name = stack.top();
                stack.pop();

                PycRef<ASTNode> slice = new ASTSlice(ASTSlice::SLICE3, lower, upper);
                stack.push(new ASTSubscr(name, slice));
            }
            break;
        case Pyc::STORE_ATTR_A:
            {
                if (unpack) {
                    PycRef<ASTNode> name = stack.top();
                    stack.pop();
                    PycRef<ASTNode> attr = new ASTBinary(name, new ASTName(code->getName(operand)), ASTBinary::BIN_ATTR);

                    append_unpack_target(attr);
                } else {
                    PycRef<ASTNode> name = stack.top();
                    stack.pop();
                    PycRef<ASTNode> value = stack.top();
                    stack.pop();
                    PycRef<ASTNode> attr = new ASTBinary(name, new ASTName(code->getName(operand)), ASTBinary::BIN_ATTR);
                    if (bind_store_target(mod, curblock, value, attr)) break;
                    if (value.type() == ASTNode::NODE_CHAINSTORE) {
                        append_to_chain_store(value, attr, stack, curblock);
                    } else {
                        curblock->append(new ASTStore(value, attr));
                    }
                }
            }
            break;
        case Pyc::STORE_DEREF_A:
            {
                if (unpack) {
                    PycRef<ASTNode> name = new ASTName(code->getCellVar(mod, operand));

                    append_unpack_target(name);
                } else {
                    PycRef<ASTNode> value = stack.top();
                    stack.pop();
                    PycRef<ASTNode> name = new ASTName(code->getCellVar(mod, operand));

                    if (bind_store_target(mod, curblock, value, name)) break;
                    if (mod->majorVer() == 2 && mod->minorVer() == 7 &&
                        value.type() == ASTNode::NODE_NAME &&
                        stack.top().type() == ASTNode::NODE_IMPORT) {
                        // nxscriptpp: bind function-scope from-import names.
                        stack.top().cast<ASTImport>()->add_store(new ASTStore(value, name));
                    } else if (value.type() == ASTNode::NODE_CHAINSTORE) {
                        append_to_chain_store(value, name, stack, curblock);
                    } else {
                        curblock->append(new ASTStore(value, name));
                    }
                }
            }
            break;
        case Pyc::STORE_FAST_A:
            {
                if (unpack) {
                    PycRef<ASTNode> name;

                    if (mod->verCompare(1, 3) < 0)
                        name = new ASTName(code->getName(operand));
                    else
                        name = new ASTName(code->getLocal(operand));

                    append_unpack_target(name);
                } else {
                    PycRef<ASTNode> value = stack.top();
                    stack.pop();
                    PycRef<ASTNode> name;

                    if (mod->verCompare(1, 3) < 0)
                        name = new ASTName(code->getName(operand));
                    else
                        name = new ASTName(code->getLocal(operand));

                    if (name.cast<ASTName>()->name()->value()[0] == '_'
                            && name.cast<ASTName>()->name()->value()[1] == '[') {
                        /* Don't show stores of list comp append objects. */
                        break;
                    }

                    if (curblock->blktype() == ASTBlock::BLK_EXCEPT &&
                        bind_store_target(mod, curblock, value, name)) break;
                    if (curblock->blktype() == ASTBlock::BLK_FOR
                            && !curblock->inited()) {
                        curblock.cast<ASTIterBlock>()->setIndex(name);
                    } else if (curblock->blktype() == ASTBlock::BLK_WITH
                                   && !curblock->inited()) {
                        curblock.cast<ASTWithBlock>()->setExpr(value);
                        curblock.cast<ASTWithBlock>()->setVar(name);
                    } else if (mod->majorVer() == 2 && mod->minorVer() == 7 &&
                        value.type() == ASTNode::NODE_NAME &&
                        stack.top().type() == ASTNode::NODE_IMPORT) {
                        // nxscriptpp: bind function-scope from-import names.
                        stack.top().cast<ASTImport>()->add_store(new ASTStore(value, name));
                    } else if (value.type() == ASTNode::NODE_CHAINSTORE) {
                        append_to_chain_store(value, name, stack, curblock);
                    } else {
                        curblock->append(new ASTStore(value, name));
                    }
                }
            }
            break;
        case Pyc::STORE_GLOBAL_A:
            {
                PycRef<ASTNode> name = new ASTName(code->getName(operand));
                code->markGlobal(name.cast<ASTName>()->name());

                if (unpack) {
                    append_unpack_target(name);
                } else {
                    PycRef<ASTNode> value = stack.top();
                    stack.pop();
                    if (bind_store_target(mod, curblock, value, name)) break;
                    if (mod->majorVer() == 2 && mod->minorVer() == 7 &&
                        value.type() == ASTNode::NODE_NAME &&
                        stack.top().type() == ASTNode::NODE_IMPORT) {
                        // nxscriptpp: bind function-scope from-import names.
                        stack.top().cast<ASTImport>()->add_store(new ASTStore(value, name));
                    } else if (value.type() == ASTNode::NODE_CHAINSTORE) {
                        append_to_chain_store(value, name, stack, curblock);
                    } else {
                        curblock->append(new ASTStore(value, name));
                    }
                }

            }
            break;
        case Pyc::STORE_NAME_A:
            {
                if (unpack) {
                    PycRef<ASTNode> name = new ASTName(code->getName(operand));

                    append_unpack_target(name);
                } else {
                    PycRef<ASTNode> value = stack.top();
                    stack.pop();

                    PycRef<PycString> varname = code->getName(operand);
                    if (varname->length() >= 2 && varname->value()[0] == '_'
                            && varname->value()[1] == '[') {
                        /* Don't show stores of list comp append objects. */
                        break;
                    }

                    // CPython drops a class name's leading underscores
                    // when it mangles a private declaration.
                    if (mod->verCompare(2, 7) == 0 && printClassDocstring && !code.isIdent(mod->code())) {
                        const auto& class_name = code->name()->strValue();
                        const auto start = class_name.find_first_not_of('_');
                        if (start != std::string::npos) {
                            const auto prefix = "_" + class_name.substr(start);
                            if (varname->startsWith(prefix + "__")) {
                                const auto name = varname->strValue().substr(prefix.size());
                                varname = new PycString();
                                varname->setValue(name);
                            }
                        }
                    } else if (mod->verCompare(2, 7) != 0) {
                        const auto prefix = "_" + code->name()->strValue();
                        if (varname->startsWith(prefix + "__"))
                            varname->setValue(varname->strValue().substr(prefix.size()));
                    }

                    PycRef<ASTNode> name = new ASTName(varname);

                    if (curblock->blktype() == ASTBlock::BLK_EXCEPT &&
                        bind_store_target(mod, curblock, value, name)) break;
                    if (curblock->blktype() == ASTBlock::BLK_FOR
                            && !curblock->inited()) {
                        curblock.cast<ASTIterBlock>()->setIndex(name);
                    } else if (stack.top().type() == ASTNode::NODE_IMPORT) {
                        PycRef<ASTImport> import = stack.top().cast<ASTImport>();

                        import->add_store(new ASTStore(value, name));
                    } else if (curblock->blktype() == ASTBlock::BLK_WITH
                               && !curblock->inited()) {
                        curblock.cast<ASTWithBlock>()->setExpr(value);
                        curblock.cast<ASTWithBlock>()->setVar(name);
                    } else if (value.type() == ASTNode::NODE_CHAINSTORE) {
                        append_to_chain_store(value, name, stack, curblock);
                    } else {
                        curblock->append(new ASTStore(value, name));

                        if (value.type() == ASTNode::NODE_INVALID)
                            break;
                    }
                }
            }
            break;
        case Pyc::STORE_SLICE_0:
            {
                PycRef<ASTNode> dest = stack.top();
                stack.pop();
                PycRef<ASTNode> target = new ASTSubscr(dest, new ASTSlice(ASTSlice::SLICE0));
                if (unpack) {
                    append_unpack_target(target);
                    break;
                }
                const auto value = StackPopTop(stack);
                if (bind_store_target(mod, curblock, value, target))
                    break;
                if (value.type() == ASTNode::NODE_CHAINSTORE)
                    append_to_chain_store(value, target, stack, curblock);
                else
                    curblock->append(new ASTStore(value, target));
            }
            break;
        case Pyc::STORE_SLICE_1:
            {
                PycRef<ASTNode> upper = stack.top();
                stack.pop();
                PycRef<ASTNode> dest = stack.top();
                stack.pop();
                PycRef<ASTNode> target = new ASTSubscr(dest, new ASTSlice(ASTSlice::SLICE1, upper));
                if (unpack) {
                    append_unpack_target(target);
                    break;
                }
                const auto value = StackPopTop(stack);
                if (bind_store_target(mod, curblock, value, target))
                    break;
                if (value.type() == ASTNode::NODE_CHAINSTORE)
                    append_to_chain_store(value, target, stack, curblock);
                else
                    curblock->append(new ASTStore(value, target));
            }
            break;
        case Pyc::STORE_SLICE_2:
            {
                PycRef<ASTNode> lower = stack.top();
                stack.pop();
                PycRef<ASTNode> dest = stack.top();
                stack.pop();
                PycRef<ASTNode> target = new ASTSubscr(dest, new ASTSlice(ASTSlice::SLICE2, NULL, lower));
                if (unpack) {
                    append_unpack_target(target);
                    break;
                }
                const auto value = StackPopTop(stack);
                if (bind_store_target(mod, curblock, value, target))
                    break;
                if (value.type() == ASTNode::NODE_CHAINSTORE)
                    append_to_chain_store(value, target, stack, curblock);
                else
                    curblock->append(new ASTStore(value, target));
            }
            break;
        case Pyc::STORE_SLICE_3:
            {
                PycRef<ASTNode> lower = stack.top();
                stack.pop();
                PycRef<ASTNode> upper = stack.top();
                stack.pop();
                PycRef<ASTNode> dest = stack.top();
                stack.pop();
                PycRef<ASTNode> target = new ASTSubscr(dest, new ASTSlice(ASTSlice::SLICE3, upper, lower));
                if (unpack) {
                    append_unpack_target(target);
                    break;
                }
                const auto value = StackPopTop(stack);
                if (bind_store_target(mod, curblock, value, target))
                    break;
                if (value.type() == ASTNode::NODE_CHAINSTORE)
                    append_to_chain_store(value, target, stack, curblock);
                else
                    curblock->append(new ASTStore(value, target));
            }
            break;
        case Pyc::STORE_SUBSCR:
            {
                if (unpack) {
                    PycRef<ASTNode> subscr = stack.top();
                    stack.pop();
                    PycRef<ASTNode> dest = stack.top();
                    stack.pop();

                    PycRef<ASTNode> save = new ASTSubscr(dest, subscr);

                    append_unpack_target(save);
                } else {
                    PycRef<ASTNode> subscr = stack.top();
                    stack.pop();
                    PycRef<ASTNode> dest = stack.top();
                    stack.pop();
                    PycRef<ASTNode> src = stack.top();
                    stack.pop();

                    if (bind_store_target(mod, curblock, src, new ASTSubscr(dest, subscr))) break;

                    // If variable annotations are enabled, we'll need to check for them here.
                    // Python handles a varaible annotation by setting:
                    // __annotations__['var-name'] = type
                    const bool found_annotated_var = (variable_annotations && dest->type() == ASTNode::Type::NODE_NAME
                                                      && dest.cast<ASTName>()->name()->isEqual("__annotations__"));

                    if (found_annotated_var) {
                        // Annotations can be done alone or as part of an assignment.
                        // In the case of an assignment, we'll see a NODE_STORE on the stack.
                        if (!curblock->nodes().empty() && curblock->nodes().back()->type() == ASTNode::Type::NODE_STORE) {
                            // Replace the existing NODE_STORE with a new one that includes the annotation.
                            PycRef<ASTStore> store = curblock->nodes().back().cast<ASTStore>();
                            curblock->removeLast();
                            curblock->append(new ASTStore(store->src(),
                                                          new ASTAnnotatedVar(subscr, src)));
                        } else {
                            curblock->append(new ASTAnnotatedVar(subscr, src));
                        }
                    } else {
                        if (dest.type() == ASTNode::NODE_MAP && mod->verCompare(2, 7) != 0) {
                            dest.cast<ASTMap>()->add(subscr, src);
                        } else if (src.type() == ASTNode::NODE_CHAINSTORE) {
                            append_to_chain_store(src, new ASTSubscr(dest, subscr), stack, curblock);
                        } else {
                            curblock->append(new ASTStore(src, new ASTSubscr(dest, subscr)));
                        }
                    }
                }
            }
            break;
        case Pyc::UNARY_CALL:
            {
                PycRef<ASTNode> func = stack.top();
                stack.pop();
                stack.push(new ASTCall(func, ASTCall::pparam_t(), ASTCall::kwparam_t()));
            }
            break;
        case Pyc::UNARY_CONVERT:
            {
                PycRef<ASTNode> name = stack.top();
                stack.pop();
                stack.push(new ASTConvert(name));
            }
            break;
        case Pyc::UNARY_INVERT:
            {
                PycRef<ASTNode> arg = stack.top();
                stack.pop();
                stack.push(new ASTUnary(arg, ASTUnary::UN_INVERT));
            }
            break;
        case Pyc::UNARY_NEGATIVE:
            {
                PycRef<ASTNode> arg = stack.top();
                stack.pop();
                stack.push(new ASTUnary(arg, ASTUnary::UN_NEGATIVE));
            }
            break;
        case Pyc::UNARY_NOT:
            {
                PycRef<ASTNode> arg = stack.top();
                stack.pop();
                stack.push(new ASTUnary(arg, ASTUnary::UN_NOT));
            }
            break;
        case Pyc::UNARY_POSITIVE:
            {
                PycRef<ASTNode> arg = stack.top();
                stack.pop();
                stack.push(new ASTUnary(arg, ASTUnary::UN_POSITIVE));
            }
            break;
        case Pyc::UNPACK_LIST_A:
        case Pyc::UNPACK_TUPLE_A:
        case Pyc::UNPACK_SEQUENCE_A:
            {
                if (operand == 0 && unpack > 0 && mod->verCompare(2, 7) == 0) {
                    append_unpack_target(new ASTList(ASTList::value_t{}));
                    break;
                }
                if (unpack > 0)
                    unpack_parents.push_back(unpack);
                unpack = operand;
                if (unpack > 0) {
                    ASTTuple::value_t vals;
                    stack.push(new ASTTuple(vals));
                } else {
                    // An empty tuple is illegal as an assignment target in Python 2.7.
                    PycRef<ASTNode> target;
                    if (mod->verCompare(2, 7) == 0)
                        target = new ASTList(ASTList::value_t{});
                    else
                        target = new ASTTuple(ASTTuple::value_t{});
                    if (curblock->blktype() == ASTBlock::BLK_FOR && !curblock->inited()) {
                        stack.pop();
                        curblock.cast<ASTIterBlock>()->setIndex(target);
                    } else if (stack.top().type() == ASTNode::NODE_CHAINSTORE) {
                        auto chainStore = stack.top();
                        stack.pop();
                        append_to_chain_store(chainStore, target, stack, curblock);
                    } else {
                        curblock->append(new ASTStore(stack.top(), target));
                        stack.pop();
                    }
                }
            }
            break;
        case Pyc::YIELD_FROM:
            {
                PycRef<ASTNode> dest = stack.top();
                stack.pop();
                // TODO: Support yielding into a non-null destination
                PycRef<ASTNode> value = stack.top();
                if (value) {
                    value->setProcessed();
                    curblock->append(new ASTReturn(value, ASTReturn::YIELD_FROM));
                }
            }
            break;
        case Pyc::YIELD_VALUE:
        case Pyc::INSTRUMENTED_YIELD_VALUE_A:
            {
                PycRef<ASTNode> value = stack.top();
                stack.pop();
                if (generator_expression) {
                    if (generator)
                        throw std::runtime_error("multiple generator expression yields");
                    generator = new ASTComprehension(value, true);
                    stack.push(generator.cast<ASTNode>());
                    stack.push(nullptr); // yield's resumed value is discarded by POP_TOP.
                } else if (mod->verCompare(2, 7) == 0) {
                    auto probe = source;
                    int after = pos, next, arg;
                    bc_next(probe, mod, next, arg, after);
                    // A POP_TOP shared by a short-circuit expression discards
                    // the expression's result, including the value sent into yield.
                    const bool joins_value = !value_conditions.empty() && value_conditions.back().end == pos;
                    if (next == Pyc::POP_TOP && !joins_value) {
                        curblock->append(new ASTReturn(value, ASTReturn::YIELD));
                        source = probe;
                        pos = after;
                    } else {
                        stack.push(new ASTYieldExpr(value));
                    }
                } else {
                    curblock->append(new ASTReturn(value, ASTReturn::YIELD));
                }
            }
            break;
        case Pyc::SETUP_ANNOTATIONS:
            variable_annotations = true;
            break;
        case Pyc::PRECALL_A:
        case Pyc::RESUME_A:
        case Pyc::INSTRUMENTED_RESUME_A:
            /* We just entirely ignore this / no-op */
            break;
        case Pyc::CACHE:
            /* These "fake" opcodes are used as placeholders for optimizing
               certain opcodes in Python 3.11+.  Since we have no need for
               that during disassembly/decompilation, we can just treat these
               as no-ops. */
            break;
        case Pyc::PUSH_NULL:
            stack.push(nullptr);
            break;
        case Pyc::GEN_START_A:
            stack.pop();
            break;
        case Pyc::SWAP_A:
            {
                unpack = operand;
                ASTTuple::value_t values;
                ASTTuple::value_t next_tuple;
                values.resize(operand);
                for (int i = 0; i < operand; i++) {
                    values[operand - i - 1] = stack.top();
                    stack.pop();
                }
                auto tup = new ASTTuple(values);
                tup->setRequireParens(false);
                auto next_tup = new ASTTuple(next_tuple);
                next_tup->setRequireParens(false);
                stack.push(tup);
                stack.push(next_tup);
            }
            break;
        case Pyc::BINARY_SLICE:
            {
                PycRef<ASTNode> end = stack.top();
                stack.pop();
                PycRef<ASTNode> start = stack.top();
                stack.pop();
                PycRef<ASTNode> dest = stack.top();
                stack.pop();

                if (start.type() == ASTNode::NODE_OBJECT
                        && start.cast<ASTObject>()->object() == Pyc_None) {
                    start = NULL;
                }

                if (end.type() == ASTNode::NODE_OBJECT
                        && end.cast<ASTObject>()->object() == Pyc_None) {
                    end = NULL;
                }

                PycRef<ASTNode> slice;
                if (start == NULL && end == NULL) {
                    slice = new ASTSlice(ASTSlice::SLICE0);
                } else if (start == NULL) {
                    slice = new ASTSlice(ASTSlice::SLICE2, start, end);
                } else if (end == NULL) {
                    slice = new ASTSlice(ASTSlice::SLICE1, start, end);
                } else {
                    slice = new ASTSlice(ASTSlice::SLICE3, start, end);
                }
                stack.push(new ASTSubscr(dest, slice));
            }
            break;
        case Pyc::STORE_SLICE:
            {
                PycRef<ASTNode> end = stack.top();
                stack.pop();
                PycRef<ASTNode> start = stack.top();
                stack.pop();
                PycRef<ASTNode> dest = stack.top();
                stack.pop();
                PycRef<ASTNode> values = stack.top();
                stack.pop();

                if (start.type() == ASTNode::NODE_OBJECT
                        && start.cast<ASTObject>()->object() == Pyc_None) {
                    start = NULL;
                }

                if (end.type() == ASTNode::NODE_OBJECT
                        && end.cast<ASTObject>()->object() == Pyc_None) {
                    end = NULL;
                }

                PycRef<ASTNode> slice;
                if (start == NULL && end == NULL) {
                    slice = new ASTSlice(ASTSlice::SLICE0);
                } else if (start == NULL) {
                    slice = new ASTSlice(ASTSlice::SLICE2, start, end);
                } else if (end == NULL) {
                    slice = new ASTSlice(ASTSlice::SLICE1, start, end);
                } else {
                    slice = new ASTSlice(ASTSlice::SLICE3, start, end);
                }

                curblock->append(new ASTStore(values, new ASTSubscr(dest, slice)));
            }
            break;
        case Pyc::COPY_A:
            {
                PycRef<ASTNode> value = stack.top(operand);
                stack.push(value);
            }
            break;
        default:
            fprintf(stderr, "Unsupported opcode: %s (%d)\n", Pyc::OpcodeName(opcode), opcode);
            cleanBuild = false;
            return new ASTNodeList(defblock->nodes());
        }

        else_pop =  ( (curblock->blktype() == ASTBlock::BLK_ELSE)
                      || (curblock->blktype() == ASTBlock::BLK_IF)
                      || (curblock->blktype() == ASTBlock::BLK_ELIF) )
                 && (curblock->end() == pos);
    }

    if (!comprehension_alternatives.empty() || !filter_conjunctions.empty())
        throw std::runtime_error("unclosed comprehension filter");
    if (hidden_comprehension) {
        if (!generator || generator->generators().empty() || outer_loads != 1 ||
            blocks.size() != 1 || !stack_hist.empty() || !value_conditions.empty() ||
            defblock->nodes().size() != 1 || defblock->nodes().front().type() != ASTNode::NODE_RETURN)
            throw std::runtime_error("unsupported generator expression body");
        const auto terminal = defblock->nodes().front().cast<ASTReturn>();
        const bool valid_exit = generator_expression
            ? terminal->value() == nullptr && stack.get_size() == 1 && stack.top().isIdent(generator.cast<ASTNode>())
            : stack.empty() && terminal->value().isIdent(generator.cast<ASTNode>());
        if (terminal->rettype() != ASTReturn::RETURN || !valid_exit)
            throw std::runtime_error("unsupported generator expression exit");
        for (const auto& loop : generator->generators())
            if (!loop->nodes().empty() || !loop->index())
                throw std::runtime_error("unsupported generator expression statements");
        return generator.cast<ASTNode>();
    }

    if (!value_conditions.empty() || tested_condition)
        throw std::runtime_error("unclosed value or tested condition");
    if (!comparison_chains.empty())
        throw std::runtime_error("unclosed comparison chain");

    if (stack_hist.size()) {
        while (stack_hist.size()) {
            stack_hist.pop();
        }
    }

    if (blocks.size() > 1) {
        fputs("Warning: block stack is not empty!\n", stderr);

        while (blocks.size() > 1) {
            PycRef<ASTBlock> tmp = nxscriptpp_checked_block_top(blocks);
            nxscriptpp_checked_block_pop(blocks);

            nxscriptpp_checked_block_top(blocks)->append(tmp.cast<ASTNode>());
        }
    }

    cleanBuild = true;
    PycRef<ASTNodeList> result = new ASTNodeList(defblock->nodes());
    if (unoptimized_literal_operation)
        result->mark_unoptimized_literal_operation();
    return result.cast<ASTNode>();
}

PycRef<ASTNode> BuildFromCode(PycRef<PycCode> code, PycModule* mod)
{
    return build_code(code, mod);
}

static void append_to_chain_store(const PycRef<ASTNode> &chainStore,
        PycRef<ASTNode> item, FastStack& stack, const PycRef<ASTBlock>& curblock)
{
    stack.pop();    // ignore identical source object.
    const auto chain = chainStore.cast<ASTChainStore>();
    chain->append(item);
    const int base = chain->stack_base();
    if (base >= 0 ? stack.get_size() <= base : stack.top().type() == PycObject::TYPE_NULL) {
        curblock->append(chainStore);
    } else {
        stack.push(chainStore);
    }
}

static int binary_precedence(int op)
{
    switch (op) {
    case ASTBinary::BIN_ATTR: return 0;
    case ASTBinary::BIN_POWER: return 1;
    case ASTBinary::BIN_MAT_MULTIPLY:
    case ASTBinary::BIN_MULTIPLY:
    case ASTBinary::BIN_DIVIDE:
    case ASTBinary::BIN_FLOOR_DIVIDE:
    case ASTBinary::BIN_MODULO: return 2;
    case ASTBinary::BIN_ADD:
    case ASTBinary::BIN_SUBTRACT: return 3;
    case ASTBinary::BIN_LSHIFT:
    case ASTBinary::BIN_RSHIFT: return 4;
    case ASTBinary::BIN_AND: return 5;
    case ASTBinary::BIN_XOR: return 6;
    case ASTBinary::BIN_OR: return 7;
    case ASTBinary::BIN_LOG_AND: return 8;
    case ASTBinary::BIN_LOG_OR: return 9;
    default: return 10; // Augmented assignments already delimit the RHS.
    }
}

static int cmp_prec(PycRef<ASTNode> parent, PycRef<ASTNode> child)
{
    /* Determine whether the parent has higher precedence than therefore
       child, so we don't flood the source code with extraneous parens.
       Else we'd have expressions like (((a + b) + c) + d) when therefore
       equivalent, a + b + c + d would suffice. */

    if (parent.type() == ASTNode::NODE_UNARY && parent.cast<ASTUnary>()->op() == ASTUnary::UN_NOT)
        return 1;   // Always parenthesize not(x)
    if (child.type() == ASTNode::NODE_BINARY) {
        PycRef<ASTBinary> binChild = child.cast<ASTBinary>();
        if (parent.type() == ASTNode::NODE_BINARY) {
            PycRef<ASTBinary> binParent = parent.cast<ASTBinary>();
            const int difference = binary_precedence(binChild->op()) - binary_precedence(binParent->op());
            if (difference != 0)
                return difference;
            // Equal precedence groups associate left, except exponentiation.
            const bool left_child = binParent->left().isIdent(child);
            return binParent->op() == ASTBinary::BIN_POWER ? left_child : !left_child;
        }
        else if (parent.type() == ASTNode::NODE_COMPARE)
            return (binChild->op() == ASTBinary::BIN_LOG_AND ||
                    binChild->op() == ASTBinary::BIN_LOG_OR) ? 1 : -1;
        else if (parent.type() == ASTNode::NODE_UNARY)
            return (binChild->op() == ASTBinary::BIN_POWER) ? -1 : 1;
    } else if (child.type() == ASTNode::NODE_UNARY) {
        PycRef<ASTUnary> unChild = child.cast<ASTUnary>();
        if (parent.type() == ASTNode::NODE_BINARY) {
            PycRef<ASTBinary> binParent = parent.cast<ASTBinary>();
            if (binParent->op() == ASTBinary::BIN_LOG_AND ||
                binParent->op() == ASTBinary::BIN_LOG_OR)
                return -1;
            else if (unChild->op() == ASTUnary::UN_NOT)
                return 1;
            else if (binParent->op() == ASTBinary::BIN_POWER)
                return 1;
            else
                return -1;
        } else if (parent.type() == ASTNode::NODE_COMPARE) {
            return (unChild->op() == ASTUnary::UN_NOT) ? 1 : -1;
        } else if (parent.type() == ASTNode::NODE_UNARY) {
            return unChild->op() - parent.cast<ASTUnary>()->op();
        }
    } else if (child.type() == ASTNode::NODE_COMPARE) {
        if (parent.type() == ASTNode::NODE_BINARY)
            return (parent.cast<ASTBinary>()->op() == ASTBinary::BIN_LOG_AND ||
                    parent.cast<ASTBinary>()->op() == ASTBinary::BIN_LOG_OR) ? -1 : 1;
        else if (parent.type() == ASTNode::NODE_COMPARE)
            return 1; // Unparenthesized comparisons become a comparison chain.
        else if (parent.type() == ASTNode::NODE_UNARY)
            return (parent.cast<ASTUnary>()->op() == ASTUnary::UN_NOT) ? -1 : 1;
    }

    /* For normal nodes, don't parenthesize anything */
    return -1;
}

static void print_ordered(PycRef<ASTNode> parent, PycRef<ASTNode> child,
                          PycModule* mod, std::ostream& pyc_output)
{
    if (child.type() == ASTNode::NODE_BINARY ||
        child.type() == ASTNode::NODE_COMPARE) {
        if (cmp_prec(parent, child) > 0) {
            pyc_output << "(";
            print_src(child, mod, pyc_output);
            pyc_output << ")";
        } else {
            print_src(child, mod, pyc_output);
        }
    } else if (child.type() == ASTNode::NODE_UNARY) {
        if (cmp_prec(parent, child) > 0) {
            pyc_output << "(";
            print_src(child, mod, pyc_output);
            pyc_output << ")";
        } else {
            print_src(child, mod, pyc_output);
        }
    } else {
        print_src(child, mod, pyc_output);
    }
}

// Calls and indexing require an atom or a preceding primary expression.
static void print_primary(PycRef<ASTNode> value, PycModule* mod, std::ostream& out)
{
    const bool group = value.type() == ASTNode::NODE_UNARY || value.type() == ASTNode::NODE_COMPARE ||
        value.type() == ASTNode::NODE_TERNARY ||
        (value.type() == ASTNode::NODE_BINARY && value.cast<ASTBinary>()->op() != ASTBinary::BIN_ATTR);
    if (group) out << '(';
    print_src(value, mod, out);
    if (group) out << ')';
}

static void start_line(int indent, std::ostream& pyc_output)
{
    if (inLambda)
        return;
    for (int i=0; i<indent; i++)
        pyc_output << "    ";
}

static void end_line(std::ostream& pyc_output)
{
    if (inLambda)
        return;
    pyc_output << "\n";
}

int cur_indent = -1;
static void print_block(PycRef<ASTBlock> blk, PycModule* mod,
                        std::ostream& pyc_output)
{
    ASTBlock::list_t lines = blk->nodes();

    if (lines.size() == 0) {
        PycRef<ASTNode> pass = new ASTKeyword(ASTKeyword::KW_PASS);
        start_line(cur_indent, pyc_output);
        print_src(pass, mod, pyc_output);
    }

    for (auto ln = lines.cbegin(); ln != lines.cend();) {
        if ((*ln).cast<ASTNode>().type() != ASTNode::NODE_NODELIST) {
            start_line(cur_indent, pyc_output);
        }
        print_src(*ln, mod, pyc_output);
        if (++ln != lines.end()) {
            end_line(pyc_output);
        }
    }
}

void print_formatted_value(PycRef<ASTFormattedValue> formatted_value, PycModule* mod,
                           std::ostream& pyc_output)
{
    pyc_output << "{";
    print_src(formatted_value->val(), mod, pyc_output);

    switch (formatted_value->conversion() & ASTFormattedValue::CONVERSION_MASK) {
    case ASTFormattedValue::NONE:
        break;
    case ASTFormattedValue::STR:
        pyc_output << "!s";
        break;
    case ASTFormattedValue::REPR:
        pyc_output << "!r";
        break;
    case ASTFormattedValue::ASCII:
        pyc_output << "!a";
        break;
    }
    if (formatted_value->conversion() & ASTFormattedValue::HAVE_FMT_SPEC) {
        pyc_output << ":" << formatted_value->format_spec().cast<ASTObject>()->object().cast<PycString>()->value();
    }
    pyc_output << "}";
}

static std::unordered_set<ASTNode *> node_seen;

static void print_optimizer_gap(std::ostream& out)
{
    // CPython 2.7 skips its peephole pass when its line table contains
    // a 255-byte delta. A line gap keeps that compilation mode in source.
    static const std::string gap(255, '\n');
    out << "# Preserve Python 2.7 code compiled without peephole optimization.\n" << gap;
}

static PycRef<ASTBinary> logical_binary(const PycRef<ASTNode>& value)
{
    if (value.type() == ASTNode::NODE_BINARY) {
        const auto binary = value.cast<ASTBinary>();
        if (binary->op() == ASTBinary::BIN_LOG_AND || binary->op() == ASTBinary::BIN_LOG_OR)
            return binary;
    }
    return nullptr;
}

static bool has_distributable_test(const PycRef<ASTNode>& value, bool negative, unsigned depth = 0)
{
    if (depth == 64)
        return false;
    if (const auto binary = logical_binary(value))
        return negative || has_distributable_test(binary->left(), false, depth + 1) ||
            has_distributable_test(binary->right(), false, depth + 1);
    const auto unary = value.try_cast<ASTUnary>();
    return unary && unary->op() == ASTUnary::UN_NOT &&
        (negative || has_distributable_test(unary->operand(), true, depth + 1));
}

static PycRef<ASTNode> distribute_condition(const PycRef<ASTNode>& value, bool negative, unsigned depth = 0)
{
    if (depth == 64)
        throw std::runtime_error("condition nesting limit");
    if (const auto binary = logical_binary(value)) {
        auto left = distribute_condition(binary->left(), negative, depth + 1);
        auto right = distribute_condition(binary->right(), negative, depth + 1);
        if (!negative && left.isIdent(binary->left()) && right.isIdent(binary->right()))
            return value;
        auto op = binary->op();
        if (negative)
            op = op == ASTBinary::BIN_LOG_AND ? ASTBinary::BIN_LOG_OR : ASTBinary::BIN_LOG_AND;
        return new ASTBinary(std::move(left), std::move(right), op);
    }
    const auto unary = value.try_cast<ASTUnary>();
    if (unary && unary->op() == ASTUnary::UN_NOT)
        return distribute_condition(unary->operand(), !negative, depth + 1);
    if (negative)
        return new ASTUnary(value, ASTUnary::UN_NOT);
    return value;
}

static PycRef<ASTNode> collapse_negated_tests(const PycRef<ASTNode>& value, unsigned depth = 0)
{
    if (depth == 64)
        return value;
    if (const auto binary = logical_binary(value)) {
        auto left = collapse_negated_tests(binary->left(), depth + 1);
        auto right = collapse_negated_tests(binary->right(), depth + 1);
        if (left.isIdent(binary->left()) && right.isIdent(binary->right()))
            return value;
        return new ASTBinary(std::move(left), std::move(right), binary->op());
    }
    const auto negated = value.try_cast<ASTUnary>();
    if (!negated || negated->op() != ASTUnary::UN_NOT)
        return value;
    const auto joined = logical_binary(negated->operand());
    if (!joined)
        return value;
    const auto left = joined->left().try_cast<ASTUnary>();
    const auto right = joined->right().try_cast<ASTUnary>();
    if (!left || !right || left->op() != ASTUnary::UN_NOT || right->op() != ASTUnary::UN_NOT)
        return value;
    const auto lhs = left->operand(), rhs = right->operand();
    const auto negation = [](const PycRef<ASTNode>& node) {
        const auto unary = node.try_cast<ASTUnary>();
        return unary && unary->op() == ASTUnary::UN_NOT;
    };
    if (!(lhs.type() == ASTNode::NODE_NAME && rhs.type() == ASTNode::NODE_NAME) &&
        !(negation(lhs) && negation(rhs)))
        return value;
    const auto op = joined->op() == ASTBinary::BIN_LOG_OR ? ASTBinary::BIN_LOG_AND : ASTBinary::BIN_LOG_OR;
    return new ASTBinary(lhs, rhs, op);
}

static void print_condition(const ASTCondBlock& branch, PycModule* mod, std::ostream& pyc_output)
{
    const auto value = branch.cond();
    if (mod->verCompare(2, 7) == 0 && has_distributable_test(value, branch.negative()) &&
        mod->distribute_test()) {
        // Preserve explicit negations on the other arms of the predicate.
        // A negation around a value expression must still consume that value.
        if (!branch.negative()) {
            const auto collapsed = collapse_negated_tests(value);
            if (!collapsed.isIdent(value)) {
                print_src(collapsed, mod, pyc_output);
                return;
            }
        }
        print_src(distribute_condition(value, branch.negative()), mod, pyc_output);
        return;
    }
    if (!branch.negative()) {
        print_src(value, mod, pyc_output);
        return;
    }

    const bool group = logical_binary(value) != nullptr;
    pyc_output << (group ? "not (" : "not ");
    print_src(value, mod, pyc_output);
    if (group)
        pyc_output << ')';
}

void print_src(PycRef<ASTNode> node, PycModule* mod, std::ostream& pyc_output)
{
    if (node == NULL) {
        pyc_output << "None";
        cleanBuild = true;
        return;
    }

    if (node_seen.find((ASTNode *)node) != node_seen.end()) {
        fputs("WARNING: Circular reference detected\n", stderr);
        return;
    }
    node_seen.insert((ASTNode *)node);

    switch (node->type()) {
    case ASTNode::NODE_BINARY:
    case ASTNode::NODE_COMPARE:
        {
            PycRef<ASTBinary> bin = node.cast<ASTBinary>();
            if (bin->op() == ASTBinary::BIN_ATTR && node.type() == ASTNode::NODE_BINARY) {
                const auto left = bin->left();
                const auto object = left.try_cast<ASTObject>();
                if (object && (object->object().type() == PycObject::TYPE_INT ||
                               object->object().type() == PycObject::TYPE_INT64)) {
                    pyc_output << '(';
                    print_src(left, mod, pyc_output);
                    pyc_output << ')';
                } else {
                    print_primary(left, mod, pyc_output);
                }
            } else {
                print_ordered(node, bin->left(), mod, pyc_output);
            }
            pyc_output << bin->op_str();
            if (mod->verCompare(2, 7) == 0 && needs_literal_control_flow(*bin) &&
                mod->render_literal_control_flow()) {
                // The literal is the same on either path. The join keeps
                // this operation out of the compiler's literal folding.
                pyc_output << '(';
                print_src(bin->right(), mod, pyc_output);
                pyc_output << " if 1 else ";
                print_src(bin->right(), mod, pyc_output);
                pyc_output << ')';
            } else {
                print_ordered(node, bin->right(), mod, pyc_output);
            }
            if (node.type() == ASTNode::NODE_COMPARE) {
                for (const auto& [op, right] : node.cast<ASTCompare>()->get_tail()) {
                    const ASTCompare suffix(nullptr, nullptr, op);
                    pyc_output << suffix.op_str();
                    print_ordered(node, right, mod, pyc_output);
                }
            }
        }
        break;
    case ASTNode::NODE_UNARY:
        {
            PycRef<ASTUnary> un = node.cast<ASTUnary>();
            pyc_output << un->op_str();
            print_ordered(node, un->operand(), mod, pyc_output);
        }
        break;
    case ASTNode::NODE_CALL:
        {
            PycRef<ASTCall> call = node.cast<ASTCall>();
            print_primary(call->func(), mod, pyc_output);
            pyc_output << "(";
            // A long expression kept on one line can overflow Python 2.7's
            // line-table byte deltas, disabling the peephole optimizer.
            const bool wrap = mod->verCompare(2, 7) == 0 &&
                call->pparams().size() + call->kwparams().size() >= 8 && mod->preserve_optimizer_gap();
            bool first = true;
            const auto separate = [&] {
                if (!first) {
                    pyc_output << ',';
                    if (wrap) {
                        pyc_output << '\n';
                        start_line(cur_indent + 2, pyc_output);
                    } else {
                        pyc_output << ' ';
                    }
                }
                first = false;
            };
            for (const auto& param : call->pparams()) {
                separate();
                print_src(param, mod, pyc_output);
            }
            for (const auto& param : call->kwparams()) {
                separate();
                if (param.first.type() == ASTNode::NODE_NAME) {
                    pyc_output << param.first.cast<ASTName>()->name()->value() << " = ";
                } else {
                    PycRef<PycString> str_name = param.first.cast<ASTObject>()->object().cast<PycString>();
                    pyc_output << str_name->value() << " = ";
                }
                print_src(param.second, mod, pyc_output);
            }
            if (call->hasVar()) {
                separate();
                pyc_output << "*";
                print_src(call->var(), mod, pyc_output);
            }
            if (call->hasKW()) {
                separate();
                pyc_output << "**";
                print_src(call->kw(), mod, pyc_output);
            }
            pyc_output << ")";
        }
        break;
    case ASTNode::NODE_DELETE:
        {
            pyc_output << "del ";
            print_src(node.cast<ASTDelete>()->value(), mod, pyc_output);
        }
        break;
    case ASTNode::NODE_EXEC:
        {
            PycRef<ASTExec> exec = node.cast<ASTExec>();
            pyc_output << "exec ";
            // Python 2's exec grammar takes an expr here. Tests must be
            // grouped so a membership operator cannot start the namespace clause.
            print_primary(exec->statement(), mod, pyc_output);

            if (exec->globals() != NULL || exec->locals() != NULL) {
                pyc_output << " in ";
                print_src(exec->globals(), mod, pyc_output);

                if (exec->locals() != NULL
                        && exec->globals() != exec->locals()) {
                    pyc_output << ", ";
                    print_src(exec->locals(), mod, pyc_output);
                }
            }
        }
        break;
    case ASTNode::NODE_FORMATTEDVALUE:
        pyc_output << "f" F_STRING_QUOTE;
        print_formatted_value(node.cast<ASTFormattedValue>(), mod, pyc_output);
        pyc_output << F_STRING_QUOTE;
        break;
    case ASTNode::NODE_JOINEDSTR:
        pyc_output << "f" F_STRING_QUOTE;
        for (const auto& val : node.cast<ASTJoinedStr>()->values()) {
            switch (val.type()) {
            case ASTNode::NODE_FORMATTEDVALUE:
                print_formatted_value(val.cast<ASTFormattedValue>(), mod, pyc_output);
                break;
            case ASTNode::NODE_OBJECT:
                // When printing a piece of the f-string, keep the quote style consistent.
                // This avoids problems when ''' or """ is part of the string.
                print_const(pyc_output, val.cast<ASTObject>()->object(), mod, F_STRING_QUOTE, PycString::Format::source);
                break;
            default:
                fprintf(stderr, "Unsupported node type %d in NODE_JOINEDSTR\n", val.type());
            }
        }
        pyc_output << F_STRING_QUOTE;
        break;
    case ASTNode::NODE_KEYWORD:
        pyc_output << node.cast<ASTKeyword>()->word_str();
        break;
    case ASTNode::NODE_LIST:
        {
            pyc_output << "[";
            bool first = true;
            cur_indent++;
            for (const auto& val : node.cast<ASTList>()->values()) {
                if (first)
                    pyc_output << "\n";
                else
                    pyc_output << ",\n";
                start_line(cur_indent, pyc_output);
                print_src(val, mod, pyc_output);
                first = false;
            }
            cur_indent--;
            pyc_output << "]";
        }
        break;
    case ASTNode::NODE_SET:
        {
            pyc_output << "{";
            bool first = true;
            cur_indent++;
            for (const auto& val : node.cast<ASTSet>()->values()) {
                if (first)
                    pyc_output << "\n";
                else
                    pyc_output << ",\n";
                start_line(cur_indent, pyc_output);
                print_src(val, mod, pyc_output);
                first = false;
            }
            cur_indent--;
            pyc_output << "}";
        }
        break;
    case ASTNode::NODE_COMPREHENSION:
        {
            PycRef<ASTComprehension> comp = node.cast<ASTComprehension>();

            pyc_output << (comp->get_is_generator() ? "(" : comp->get_is_set() ? "{" : "[ ");
            if (comp->get_is_dict()) {
                print_src(comp->get_key(), mod, pyc_output);
                pyc_output << ": ";
            }
            print_src(comp->result(), mod, pyc_output);

            for (const auto& gen : comp->generators()) {
                pyc_output << " for ";
                print_src(gen->index(), mod, pyc_output);
                pyc_output << " in ";
                print_src(gen->iter(), mod, pyc_output);
                if (gen->condition()) {
                    pyc_output << " if ";
                    print_src(gen->condition(), mod, pyc_output);
                }
            }
            pyc_output << (comp->get_is_generator() ? ")" : comp->get_is_set() ? "}" : " ]");
        }
        break;
    case ASTNode::NODE_MAP:
        {
            pyc_output << "{";
            bool first = true;
            cur_indent++;
            for (const auto& val : node.cast<ASTMap>()->values()) {
                if (preserve_offset_gaps) {
                    if (!first)
                        pyc_output << ", ";
                } else {
                    pyc_output << (first ? "\n" : ",\n");
                    start_line(cur_indent, pyc_output);
                }
                print_src(val.first, mod, pyc_output);
                pyc_output << ": ";
                print_src(val.second, mod, pyc_output);
                first = false;
            }
            cur_indent--;
            pyc_output << " }";
        }
        break;
    case ASTNode::NODE_CONST_MAP:
        {
            PycRef<ASTConstMap> const_map = node.cast<ASTConstMap>();
            PycTuple::value_t keys = const_map->keys().cast<ASTObject>()->object().cast<PycTuple>()->values();
            ASTConstMap::values_t values = const_map->values();

            auto map = new ASTMap;
            for (const auto& key : keys) {
                // Values are pushed onto the stack in reverse order.
                PycRef<ASTNode> value = values.back();
                values.pop_back();

                map->add(new ASTObject(key), value);
            }

            print_src(map, mod, pyc_output);
        }
        break;
    case ASTNode::NODE_NAME:
        pyc_output << node.cast<ASTName>()->name()->value();
        break;
    case ASTNode::NODE_GLOBAL:
        {
            pyc_output << "global ";
            std::unordered_set<std::string_view> names;
            for (const auto& name : node.cast<ASTGlobal>()->get_names()) {
                if (names.find(name->strValue()) != names.end())
                    continue;
                if (!names.empty())
                    pyc_output << ", ";
                names.insert(name->strValue());
                pyc_output << name->value();
            }
        }
        break;
    case ASTNode::NODE_NODELIST:
        {
            cur_indent++;
            const auto lines = node.cast<ASTNodeList>();
            bool gap = lines->has_line_gap();
            for (const auto& ln : lines->nodes()) {
                if (ln.cast<ASTNode>().type() != ASTNode::NODE_NODELIST) {
                    start_line(cur_indent, pyc_output);
                }
                print_src(ln, mod, pyc_output);
                end_line(pyc_output);
                if (gap && ln.type() != ASTNode::NODE_GLOBAL && &ln != &lines->nodes().back()) {
                    print_optimizer_gap(pyc_output);
                    gap = false;
                }
            }
            cur_indent--;
        }
        break;
    case ASTNode::NODE_BLOCK:
        {
            PycRef<ASTBlock> blk = node.cast<ASTBlock>();
            if (blk->blktype() == ASTBlock::BLK_ELSE && blk->size() == 0)
                break;

            if (blk->blktype() == ASTBlock::BLK_CONTAINER) {
                end_line(pyc_output);
                print_block(blk, mod, pyc_output);
                end_line(pyc_output);
                break;
            }

            pyc_output << blk->type_str();
            if (blk->blktype() == ASTBlock::BLK_IF
                    || blk->blktype() == ASTBlock::BLK_ELIF
                    || blk->blktype() == ASTBlock::BLK_WHILE) {
                pyc_output << ' ';
                print_condition(*blk.cast<ASTCondBlock>(), mod, pyc_output);
            } else if (blk->blktype() == ASTBlock::BLK_FOR || blk->blktype() == ASTBlock::BLK_ASYNCFOR) {
                pyc_output << " ";
                print_src(blk.cast<ASTIterBlock>()->index(), mod, pyc_output);
                pyc_output << " in ";
                print_src(blk.cast<ASTIterBlock>()->iter(), mod, pyc_output);
            } else if (blk->blktype() == ASTBlock::BLK_EXCEPT &&
                    blk.cast<ASTCondBlock>()->cond() != NULL) {
                pyc_output << " ";
                const auto handler = blk.cast<ASTCondBlock>();
                print_src(handler->cond(), mod, pyc_output);
                if (const auto target = handler->get_binding()) {
                    pyc_output << " as ";
                    print_src(target, mod, pyc_output);
                }
            } else if (blk->blktype() == ASTBlock::BLK_WITH) {
                pyc_output << " ";
                print_src(blk.cast<ASTWithBlock>()->expr(), mod, pyc_output);
                PycRef<ASTNode> var = blk.try_cast<ASTWithBlock>()->var();
                if (var != NULL) {
                    pyc_output << " as ";
                    print_src(var, mod, pyc_output);
                }
            }
            pyc_output << ":\n";

            cur_indent++;
            print_block(blk, mod, pyc_output);
            cur_indent--;
        }
        break;
    case ASTNode::NODE_OBJECT:
        {
            PycRef<PycObject> obj = node.cast<ASTObject>()->object();
            if (obj.type() == PycObject::TYPE_CODE) {
                PycRef<PycCode> code = obj.cast<PycCode>();
                decompyle(code, mod, pyc_output);
            } else {
                print_const(pyc_output, obj, mod, nullptr, PycString::Format::source);
            }
        }
        break;
    case ASTNode::NODE_PRINT:
        {
            pyc_output << "print ";
            bool first = true;
            if (node.cast<ASTPrint>()->get_redirected()) {
                pyc_output << ">>";
                print_src(node.cast<ASTPrint>()->stream(), mod, pyc_output);
                first = false;
            }

            for (const auto& val : node.cast<ASTPrint>()->values()) {
                if (!first)
                    pyc_output << ", ";
                print_src(val, mod, pyc_output);
                first = false;
            }
            if (!node.cast<ASTPrint>()->eol())
                pyc_output << ",";
        }
        break;
    case ASTNode::NODE_ASSERT:
        {
            const auto statement = node.cast<ASTAssert>();
            pyc_output << "assert ";
            print_src(statement->test(), mod, pyc_output);
            if (statement->has_message()) {
                pyc_output << ", ";
                print_src(statement->message(), mod, pyc_output);
            }
        }
        break;
    case ASTNode::NODE_RAISE:
        {
            PycRef<ASTRaise> raise = node.cast<ASTRaise>();
            pyc_output << "raise ";
            bool first = true;
            for (const auto& param : raise->params()) {
                if (!first)
                    pyc_output << ", ";
                print_src(param, mod, pyc_output);
                first = false;
            }
        }
        break;
    case ASTNode::NODE_YIELD_EXPR:
        pyc_output << "(yield ";
        print_src(node.cast<ASTYieldExpr>()->value(), mod, pyc_output);
        pyc_output << ')';
        break;
    case ASTNode::NODE_RETURN:
        {
            PycRef<ASTReturn> ret = node.cast<ASTReturn>();
            PycRef<ASTNode> value = ret->value();
            if (inLambda && inPython2Generator && ret->rettype() == ASTReturn::YIELD) {
                pyc_output << "(yield ";
                print_src(value, mod, pyc_output);
                pyc_output << ')';
                break;
            }
            // A bare return loads the None constant. Python 2.7 compiles
            // an explicit return None as a lookup of the name.
            if (!inLambda && mod->verCompare(2, 7) == 0 &&
                ret->rettype() == ASTReturn::RETURN && value == nullptr) {
                pyc_output << "return";
                break;
            }
            if (!inLambda) {
                switch (ret->rettype()) {
                case ASTReturn::RETURN:
                    if (inPython2Generator) {
                        const auto constant = value.try_cast<ASTObject>();
                        if (value != nullptr && (!constant || constant->object() != Pyc_None))
                            throw std::runtime_error("value return in Python 2.7 generator");
                        pyc_output << "return";
                        break;
                    }
                    pyc_output << "return ";
                    break;
                case ASTReturn::YIELD:
                    pyc_output << "yield ";
                    break;
                case ASTReturn::YIELD_FROM:
                    if (value.type() == ASTNode::NODE_AWAITABLE) {
                        pyc_output << "await ";
                        value = value.cast<ASTAwaitable>()->expression();
                    } else {
                        pyc_output << "yield from ";
                    }
                    break;
                }
            }
            if (!inPython2Generator || inLambda || ret->rettype() != ASTReturn::RETURN)
                print_src(value, mod, pyc_output);
        }
        break;
    case ASTNode::NODE_SLICE:
        {
            PycRef<ASTSlice> slice = node.cast<ASTSlice>();

            if (slice->op() & ASTSlice::SLICE1) {
                print_src(slice->left(), mod, pyc_output);
            }
            pyc_output << ":";
            if (slice->op() & ASTSlice::SLICE2) {
                print_src(slice->right(), mod, pyc_output);
            }
        }
        break;
    case ASTNode::NODE_IMPORT:
        {
            PycRef<ASTImport> import = node.cast<ASTImport>();
            if (import->stores().size()) {
                ASTImport::list_t stores = import->stores();

                pyc_output << "from ";
                for (int level = import->level(); level > 0; --level)
                    pyc_output << '.';
                if (import->name().type() == ASTNode::NODE_IMPORT)
                    print_src(import->name().cast<ASTImport>()->name(), mod, pyc_output);
                else
                    print_src(import->name(), mod, pyc_output);
                pyc_output << " import ";

                if (stores.size() == 1) {
                    auto src = stores.front()->src();
                    auto dest = stores.front()->dest();
                    print_src(src, mod, pyc_output);

                    if (src.cast<ASTName>()->name()->value() != dest.cast<ASTName>()->name()->value()) {
                        pyc_output << " as ";
                        print_src(dest, mod, pyc_output);
                    }
                } else {
                    bool first = true;
                    for (const auto& st : stores) {
                        if (!first)
                            pyc_output << ", ";
                        print_src(st->src(), mod, pyc_output);
                        first = false;

                        if (st->src().cast<ASTName>()->name()->value() != st->dest().cast<ASTName>()->name()->value()) {
                            pyc_output << " as ";
                            print_src(st->dest(), mod, pyc_output);
                        }
                    }
                }
            } else {
                pyc_output << "import ";
                print_src(import->name(), mod, pyc_output);
            }
        }
        break;
    case ASTNode::NODE_FUNCTION:
        {
            /* Actual named functions are NODE_STORE with a name */
            pyc_output << "(lambda ";
            PycRef<ASTNode> code = node.cast<ASTFunction>()->code();
            PycRef<PycCode> code_src = code.cast<ASTObject>()->object().cast<PycCode>();
            ASTFunction::defarg_t defargs = node.cast<ASTFunction>()->defargs();
            ASTFunction::defarg_t kwdefargs = node.cast<ASTFunction>()->kwdefargs();
            auto da = defargs.cbegin();
            const auto tuple_parameters = read_tuple_parameters(code_src, mod);
            int narg = 0;
            for (int i=0; i<code_src->argCount(); i++) {
                if (narg)
                    pyc_output << ", ";
                if (!tuple_parameters.empty() && tuple_parameters[narg])
                    print_src(tuple_parameters[narg], mod, pyc_output);
                else
                    pyc_output << code_src->getLocal(narg)->value();
                ++narg;
                if ((code_src->argCount() - i) <= (int)defargs.size()) {
                    pyc_output << " = ";
                    print_src(*da++, mod, pyc_output);
                }
            }
            da = kwdefargs.cbegin();
            if (code_src->kwOnlyArgCount() != 0) {
                pyc_output << (narg == 0 ? "*" : ", *");
                for (int i = 0; i < code_src->argCount(); i++) {
                    pyc_output << ", ";
                    pyc_output << code_src->getLocal(narg++)->value();
                    if ((code_src->kwOnlyArgCount() - i) <= (int)kwdefargs.size()) {
                        pyc_output << " = ";
                        print_src(*da++, mod, pyc_output);
                    }
                }
            }
            if (mod->verCompare(2, 7) == 0) {
                if (code_src->flags() & PycCode::CO_VARARGS) {
                    if (narg)
                        pyc_output << ", ";
                    pyc_output << "*" << code_src->getLocal(narg++)->value();
                }
                if (code_src->flags() & PycCode::CO_VARKEYWORDS) {
                    if (narg)
                        pyc_output << ", ";
                    pyc_output << "**" << code_src->getLocal(narg)->value();
                }
            }
            pyc_output << ": ";

            inLambda = true;
            print_src(code, mod, pyc_output);
            inLambda = false;

            pyc_output << ")";
        }
        break;
    case ASTNode::NODE_STORE:
        {
            PycRef<ASTNode> src = node.cast<ASTStore>()->src();
            PycRef<ASTNode> dest = node.cast<ASTStore>()->dest();
            // nxscriptpp: decorated class declarations retain the class expression in a
            // chain of one-argument calls. Print declarations rather than a
            // class AST in expression position (which is not valid Python).
            if (mod->majorVer() == 2 && mod->minorVer() == 7 &&
                src.type() == ASTNode::NODE_CALL && dest.type() == ASTNode::NODE_NAME) {
                std::vector<PycRef<ASTNode>> decorators;
                auto declaration = src;
                while (declaration.type() == ASTNode::NODE_CALL) {
                    auto call = declaration.cast<ASTCall>();
                    if (call->pparams().size() != 1 || !call->kwparams().empty() || call->hasVar() || call->hasKW())
                        break;
                    decorators.push_back(call->func());
                    declaration = call->pparams().front();
                }
                const auto binding = dest.cast<ASTName>()->name()->strValue();
                bool same_declaration = false;
                if (declaration.type() == ASTNode::NODE_CLASS) {
                    auto name = declaration.cast<ASTClass>()->name();
                    same_declaration = name.type() == ASTNode::NODE_OBJECT &&
                        name.cast<ASTObject>()->object().cast<PycString>()->strValue() == binding;
                } else if (declaration.type() == ASTNode::NODE_FUNCTION) {
                    auto code = declaration.cast<ASTFunction>()->code().cast<ASTObject>()->object().cast<PycCode>();
                    same_declaration = code->name()->strValue() == binding;
                }
                if (same_declaration) {
                    for (const auto& decorator : decorators) {
                        pyc_output << "@";
                        print_src(decorator, mod, pyc_output);
                        end_line(pyc_output);
                        start_line(cur_indent, pyc_output);
                    }
                    print_src(new ASTStore(declaration, dest), mod, pyc_output);
                    break;
                }
            }

            if (src.type() == ASTNode::NODE_FUNCTION) {
                PycRef<ASTNode> code = src.cast<ASTFunction>()->code();
                PycRef<PycCode> code_src = code.cast<ASTObject>()->object().cast<PycCode>();
                bool isLambda = false;

                if (strcmp(code_src->name()->value(), "<lambda>") == 0) {
                    if (mod->verCompare(2, 7) != 0) {
                        pyc_output << "\n";
                        start_line(cur_indent, pyc_output);
                    }
                    print_src(dest, mod, pyc_output);
                    pyc_output << " = lambda ";
                    isLambda = true;
                } else {
                    if (mod->verCompare(2, 7) != 0) {
                        pyc_output << "\n";
                        start_line(cur_indent, pyc_output);
                    }
                    if (code_src->flags() & PycCode::CO_COROUTINE)
                        pyc_output << "async ";
                    pyc_output << "def ";
                    const std::string_view declared = code_src->name()->strValue();
                    if (mod->verCompare(2, 7) == 0 && dest.type() == ASTNode::NODE_NAME &&
                        !private_class_name.empty() && declared.size() > 2 &&
                        declared.substr(0, 2) == "__" && declared.substr(declared.size() - 2) != "__") {
                        const std::string_view binding = dest.cast<ASTName>()->name()->strValue();
                        if (binding.size() == 1 + private_class_name.size() + declared.size() &&
                            binding.front() == '_' && binding.substr(1, private_class_name.size()) == private_class_name &&
                            binding.substr(1 + private_class_name.size()) == declared)
                            dest = new ASTName(code_src->name());
                    }
                    print_src(dest, mod, pyc_output);
                    pyc_output << "(";
                }

                ASTFunction::defarg_t defargs = src.cast<ASTFunction>()->defargs();
                ASTFunction::defarg_t kwdefargs = src.cast<ASTFunction>()->kwdefargs();
                auto da = defargs.cbegin();
                const auto tuple_parameters = read_tuple_parameters(code_src, mod);
                // A long run of defaults on one line can put a 255-byte PC
                // delta in Python 2.7's line table and disable its optimizer.
                const bool multiline = !isLambda && mod->verCompare(2, 7) == 0 &&
                    !preserve_offset_gaps && defargs.size() >= 64;
                int narg = 0;
                for (int i = 0; i < code_src->argCount(); ++i) {
                    if (narg)
                        pyc_output << ',';
                    if (multiline) {
                        pyc_output << '\n';
                        start_line(cur_indent + 1, pyc_output);
                    } else if (narg) {
                        pyc_output << ' ';
                    }
                    if (!tuple_parameters.empty() && tuple_parameters[narg])
                        print_src(tuple_parameters[narg], mod, pyc_output);
                    else
                        pyc_output << code_src->getLocal(narg)->value();
                    ++narg;
                    if ((code_src->argCount() - i) <= (int)defargs.size()) {
                        pyc_output << " = ";
                        print_src(*da++, mod, pyc_output);
                    }
                }
                da = kwdefargs.cbegin();
                if (code_src->kwOnlyArgCount() != 0) {
                    pyc_output << (narg == 0 ? "*" : ", *");
                    for (int i = 0; i < code_src->kwOnlyArgCount(); ++i) {
                        pyc_output << ", ";
                        pyc_output << code_src->getLocal(narg++)->value();
                        if ((code_src->kwOnlyArgCount() - i) <= (int)kwdefargs.size()) {
                            pyc_output << " = ";
                            print_src(*da++, mod, pyc_output);
                        }
                    }
                }
                if (code_src->flags() & PycCode::CO_VARARGS) {
                    if (narg)
                        pyc_output << ", ";
                    pyc_output << "*" << code_src->getLocal(narg++)->value();
                }
                if (code_src->flags() & PycCode::CO_VARKEYWORDS) {
                    if (narg)
                        pyc_output << ", ";
                    pyc_output << "**" << code_src->getLocal(narg++)->value();
                }

                if (isLambda) {
                    pyc_output << ": ";
                } else {
                    pyc_output << "):\n";
                    printDocstringAndGlobals = true;
                }

                bool preLambda = inLambda;
                inLambda |= isLambda;

                print_src(code, mod, pyc_output);

                inLambda = preLambda;
            } else if (src.type() == ASTNode::NODE_CLASS) {
                if (mod->verCompare(2, 7) != 0) {
                    pyc_output << "\n";
                    start_line(cur_indent, pyc_output);
                }
                pyc_output << "class ";
                print_src(dest, mod, pyc_output);
                PycRef<ASTTuple> bases = src.cast<ASTClass>()->bases().cast<ASTTuple>();
                if (bases->values().size() > 0) {
                    pyc_output << "(";
                    bool first = true;
                    for (const auto& val : bases->values()) {
                        if (!first)
                            pyc_output << ", ";
                        print_src(val, mod, pyc_output);
                        first = false;
                    }
                    pyc_output << "):\n";
                } else {
                    // Don't put parens if there are no base classes
                    pyc_output << ":\n";
                }
                printClassDocstring = true;
                PycRef<ASTNode> code = src.cast<ASTClass>()->code().cast<ASTCall>()
                                       ->func().cast<ASTFunction>()->code();
                struct RestoreClassName {
                    std::string_view previous;
                    ~RestoreClassName() { private_class_name = previous; }
                } restore{private_class_name};
                std::string_view class_name = dest.type() == ASTNode::NODE_NAME ?
                    dest.cast<ASTName>()->name()->strValue() : std::string_view{};
                const auto start = class_name.find_first_not_of('_');
                private_class_name = start == std::string_view::npos ? std::string_view{} : class_name.substr(start);
                print_src(code, mod, pyc_output);
            } else if (src.type() == ASTNode::NODE_IMPORT) {
                PycRef<ASTImport> import = src.cast<ASTImport>();
                if (import->fromlist() != NULL) {
                    PycRef<PycObject> fromlist = import->fromlist().cast<ASTObject>()->object();
                    if (fromlist != Pyc_None) {
                        pyc_output << "from ";
                        for (int level = import->level(); level > 0; --level)
                            pyc_output << '.';
                        if (import->name().type() == ASTNode::NODE_IMPORT)
                            print_src(import->name().cast<ASTImport>()->name(), mod, pyc_output);
                        else
                            print_src(import->name(), mod, pyc_output);
                        pyc_output << " import ";
                        if (fromlist.type() == PycObject::TYPE_TUPLE ||
                                fromlist.type() == PycObject::TYPE_SMALL_TUPLE) {
                            bool first = true;
                            for (const auto& val : fromlist.cast<PycTuple>()->values()) {
                                if (!first)
                                    pyc_output << ", ";
                                pyc_output << val.cast<PycString>()->value();
                                first = false;
                            }
                        } else {
                            pyc_output << fromlist.cast<PycString>()->value();
                        }
                    } else {
                        pyc_output << "import ";
                        print_src(import->name(), mod, pyc_output);
                    }
                } else {
                    pyc_output << "import ";
                    PycRef<ASTNode> import_name = import->name();
                    print_src(import_name, mod, pyc_output);
                    const auto& imported = import_name.cast<ASTName>()->name()->strValue();
                    const auto& binding = dest.cast<ASTName>()->name()->strValue();
                    const auto implicit = mod->verCompare(2, 7) == 0 ? imported.substr(0, imported.find('.')) : imported;
                    if (import->has_dotted_alias() || binding != implicit) {
                        pyc_output << " as ";
                        print_src(dest, mod, pyc_output);
                    }
                }
            } else if (src.type() == ASTNode::NODE_BINARY
                    && src.cast<ASTBinary>()->is_inplace()) {
                print_src(src, mod, pyc_output);
            } else {
                print_src(dest, mod, pyc_output);
                pyc_output << " = ";
                print_src(src, mod, pyc_output);
            }
        }
        break;
    case ASTNode::NODE_CHAINSTORE:
        {
            for (auto& dest : node.cast<ASTChainStore>()->nodes()) {
                print_src(dest, mod, pyc_output);
                pyc_output << " = ";
            }
            print_src(node.cast<ASTChainStore>()->src(), mod, pyc_output);
        }
        break;
    case ASTNode::NODE_SUBSCR:
        {
            print_primary(node.cast<ASTSubscr>()->name(), mod, pyc_output);
            pyc_output << "[";
            auto key = node.cast<ASTSubscr>()->key();
            const auto tuple = key.try_cast<ASTTuple>();
            const auto items = tuple ? tuple->values() : ASTTuple::value_t{};
            if (std::any_of(items.begin(), items.end(),
                                    [](const auto& item) { return item.type() == ASTNode::NODE_SLICE; })) {
                // Extended slice components are only legal directly inside brackets.
                bool first = true;
                for (const auto& item : items) {
                    if (!first) pyc_output << ", ";
                    print_src(item, mod, pyc_output);
                    first = false;
                }
                if (items.size() == 1) pyc_output << ',';
            } else {
                print_src(key, mod, pyc_output);
            }
            pyc_output << "]";
        }
        break;
    case ASTNode::NODE_CONVERT:
        {
            pyc_output << "`";
            print_src(node.cast<ASTConvert>()->name(), mod, pyc_output);
            pyc_output << "`";
        }
        break;
    case ASTNode::NODE_TUPLE:
        {
            PycRef<ASTTuple> tuple = node.cast<ASTTuple>();
            const auto& values = tuple->values();
            if (tuple->requireParens())
                pyc_output << "(";
            const bool wrap = mod->verCompare(2, 7) == 0 && !preserve_offset_gaps &&
                tuple->requireParens() && (values.size() >= 20 || (values.size() >= 6 &&
                std::count_if(values.begin(), values.end(), [](const auto& value) {
                    return value.type() == ASTNode::NODE_TUPLE || value.type() == ASTNode::NODE_CALL;
                }) >= 4));
            bool first = true;
            for (const auto& val : values) {
                if (!first)
                    pyc_output << (wrap ? "," : ", ");
                if (wrap) {
                    pyc_output << '\n';
                    start_line(cur_indent + 1, pyc_output);
                }
                print_src(val, mod, pyc_output);
                first = false;
            }
            if (values.size() == 1)
                pyc_output << ',';
            if (tuple->requireParens())
                pyc_output << ')';
        }
        break;
    case ASTNode::NODE_ANNOTATED_VAR:
        {
            PycRef<ASTAnnotatedVar> annotated_var = node.cast<ASTAnnotatedVar>();
            PycRef<ASTObject> name = annotated_var->name().cast<ASTObject>();
            PycRef<ASTNode> annotation = annotated_var->annotation();

            pyc_output << name->object().cast<PycString>()->value();
            pyc_output << ": ";
            print_src(annotation, mod, pyc_output);
        }
        break;
    case ASTNode::NODE_TERNARY:
        {
            PycRef<ASTTernary> ternary = node.cast<ASTTernary>();
            pyc_output << "(";
            print_src(ternary->if_expr(), mod, pyc_output);
            const auto if_block = ternary->if_block().cast<ASTCondBlock>();
            pyc_output << " if ";
            print_condition(*if_block, mod, pyc_output);
            pyc_output << " else ";
            print_src(ternary->else_expr(), mod, pyc_output);
            pyc_output << ")";
        }
        break;
    default:
        pyc_output << "<NODE:" << node->type() << ">";
        fprintf(stderr, "Unsupported Node type: %d\n", node->type());
        cleanBuild = false;
        node_seen.erase((ASTNode *)node);
        return;
    }

    cleanBuild = true;
    node_seen.erase((ASTNode *)node);
}

static PycRef<ASTNode> lambda_expression(const ASTNodeList::list_t& nodes, unsigned depth = 0)
{
    if (nodes.empty() || depth == 64)
        throw std::runtime_error("invalid lambda expression body");
    const auto first = nodes.front();
    if (nodes.size() == 1 && first.type() == ASTNode::NODE_RETURN) {
        const auto ret = first.cast<ASTReturn>();
        if (ret->rettype() == ASTReturn::RETURN)
            return ret->value();
    }
    if (first.type() == ASTNode::NODE_BLOCK && first.cast<ASTBlock>()->blktype() == ASTBlock::BLK_IF) {
        const auto branch = first.cast<ASTCondBlock>();
        ASTNodeList::list_t tail(std::next(nodes.begin()), nodes.end());
        return new ASTTernary(first, lambda_expression(branch->nodes(), depth + 1),
                              lambda_expression(tail, depth + 1));
    }
    throw std::runtime_error("unsupported lambda statement in expression body");
}

bool print_docstring(PycRef<PycObject> obj, int indent, PycModule* mod,
                     std::ostream& pyc_output)
{
    // docstrings are translated from the bytecode __doc__ = 'string' to simply '''string'''
    auto doc = obj.try_cast<PycString>();
    if (doc != nullptr) {
        start_line(indent, pyc_output);
        doc->print(pyc_output, mod, PycString::Format::docstring);
        pyc_output << "\n";
        return true;
    }
    return false;
}

static std::unordered_set<PycCode *> code_seen;

static void print_unused_cells(const PycCode& code, PycModule* mod, std::ostream& output)
{
    const auto cells = code.cellVars();
    if (!cells || cells->size() == 0)
        return;
    const auto bytes = code.code();
    PycBuffer input(bytes->value(), bytes->length());
    std::vector<bool> captured(cells->size(), false);
    for (int at = 0, pending = cells->size(); pending && !input.atEof();) {
        int op, arg;
        bc_next(input, mod, op, arg, at);
        if (op == Pyc::LOAD_CLOSURE_A && arg >= 0 && arg < cells->size() && !captured[arg]) {
            captured[arg] = true;
            --pending;
        }
    }
    std::vector<std::string_view> unused;
    const auto letter = [](char c) {
        return c == '_' || (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z');
    };
    for (int i = 0; i < cells->size(); ++i) {
        if (captured[i]) continue;
        const auto cell = cells->get(i).cast<PycString>();
        const std::string_view name = cell->strValue();
        if (name.empty() || !letter(name.front()) || !std::all_of(name.begin() + 1, name.end(),
            [&](char c) { return letter(c) || (c >= '0' && c <= '9'); }))
            return;
        unused.push_back(name);
    }
    if (unused.empty()) return;

    // The symbol table can retain cells from a closure eliminated by
    // the compiler. A dead suite restores those bindings without code.
    start_line(cur_indent + 1, output);
    output << "if 0:\n";
    start_line(cur_indent + 2, output);
    for (const auto name : unused)
        output << name << " = ";
    output << "None\n";
    start_line(cur_indent + 2, output);
    output << "lambda: (";
    for (const auto name : unused)
        output << name << ", ";
    output << ")\n";
}

void decompyle(PycRef<PycCode> code, PycModule* mod, std::ostream& pyc_output)
{
    const PycModule::ScopeLayout scoped_layout(*mod, *code);
    if (code_seen.find((PycCode *)code) != code_seen.end()) {
        fputs("WARNING: Circular reference detected\n", stderr);
        return;
    }
    code_seen.insert((PycCode *)code);

    struct RestoreOffsetLayout {
        bool previous;
        ~RestoreOffsetLayout() { preserve_offset_gaps = previous; }
    } restore{preserve_offset_gaps};
    preserve_offset_gaps = false;
    if (mod->verCompare(2, 7) == 0) {
        const auto& lines = code->lnTable()->strValue();
        for (std::size_t i = 0; i + 1 < lines.size(); i += 2) {
            if (static_cast<unsigned char>(lines[i]) == 255) {
                // Keep a large dictionary on one source line in this scope.
                // Replacing an address delta with blank lines affects parents.
                preserve_offset_gaps = true;
                break;
            }
        }
    }

    PycRef<ASTNode> source = BuildFromCode(code, mod);

    PycRef<ASTNodeList> clean = source.cast<ASTNodeList>();
    const bool preserve_gap = mod->verCompare(2, 7) == 0 &&
        (code->lnTable()->strValue().find(char(0xff)) != std::string::npos ||
         clean->has_unoptimized_literal_operation()) &&
        mod->preserve_optimizer_gap();
    const bool module_scope = code.isIdent(mod->code());
    const bool gap_in_lambda = preserve_gap && inLambda;
    bool module_doc = false;
    if (preserve_gap && !module_scope) {
        if (gap_in_lambda)
            pyc_output << '(';
        print_optimizer_gap(pyc_output);
    }
    if (cleanBuild) {
        // The Python compiler adds some stuff that we don't really care
        // about, and would add extra code for re-compilation anyway.
        // We strip these lines out here, and then add a "pass" statement
        // if the cleaned up code is empty
        const bool class_body = printClassDocstring && !code.isIdent(mod->code());
        if (class_body && !clean->nodes().empty() && clean->nodes().front().type() == ASTNode::NODE_STORE) {
            PycRef<ASTStore> store = clean->nodes().front().cast<ASTStore>();
            if (store->src().type() == ASTNode::NODE_NAME
                    && store->dest().type() == ASTNode::NODE_NAME) {
                PycRef<ASTName> src = store->src().cast<ASTName>();
                PycRef<ASTName> dest = store->dest().cast<ASTName>();
                if (src->name()->isEqual("__name__")
                        && dest->name()->isEqual("__module__")) {
                    // __module__ = __name__
                    // Automatically added by Python 2.2.1 and later
                    clean->removeFirst();
                }
            }
        }
        if (class_body && mod->verCompare(3, 3) >= 0 && !clean->nodes().empty() &&
            clean->nodes().front().type() == ASTNode::NODE_STORE) {
            PycRef<ASTStore> store = clean->nodes().front().cast<ASTStore>();
            if (store->src().type() == ASTNode::NODE_OBJECT
                    && store->dest().type() == ASTNode::NODE_NAME) {
                PycRef<ASTObject> src = store->src().cast<ASTObject>();
                PycRef<PycString> srcString = src->object().try_cast<PycString>();
                PycRef<ASTName> dest = store->dest().cast<ASTName>();
                if (dest->name()->isEqual("__qualname__")) {
                    // __qualname__ = '<Class Name>'
                    // Automatically added by Python 3.3 and later
                    clean->removeFirst();
                }
            }
        }

        // Class and module docstrings may only appear at the beginning of their source
        if (printClassDocstring && clean->nodes().front().type() == ASTNode::NODE_STORE) {
            PycRef<ASTStore> store = clean->nodes().front().cast<ASTStore>();
            if (store->dest().type() == ASTNode::NODE_NAME &&
                    store->dest().cast<ASTName>()->name()->isEqual("__doc__") &&
                    store->src().type() == ASTNode::NODE_OBJECT) {
                if (print_docstring(store->src().cast<ASTObject>()->object(),
                        cur_indent + (code->name()->isEqual("<module>") ? 0 : 1), mod, pyc_output)) {
                    clean->removeFirst();
                    module_doc = module_scope;
                }
            }
        }
        if (clean->nodes().back().type() == ASTNode::NODE_RETURN) {
            PycRef<ASTReturn> ret = clean->nodes().back().cast<ASTReturn>();

            PycRef<ASTObject> retObj = ret->value().try_cast<ASTObject>();
            if (ret->value() == NULL || ret->value().type() == ASTNode::NODE_LOCALS ||
                    (retObj && retObj->object().type() == PycObject::TYPE_NONE)) {
                const bool lambda_none = mod->majorVer() == 2 && mod->minorVer() == 7 &&
                    code->name()->isEqual("<lambda>") && !(code->flags() & PycCode::CO_GENERATOR) &&
                    ret->rettype() == ASTReturn::RETURN &&
                    (ret->value() == NULL || (retObj && retObj->object().type() == PycObject::TYPE_NONE));
                bool follows_return = false;
                if (mod->verCompare(2, 7) == 0 && printDocstringAndGlobals && clean->nodes().size() >= 2) {
                    const auto previous = std::next(clean->nodes().rbegin())->try_cast<ASTReturn>();
                    follows_return = previous && previous->rettype() == ASTReturn::RETURN;
                }
                // CPython does not append an implicit return immediately
                // after a return in the same basic block.
                if (!lambda_none && !follows_return)
                    clean->removeLast();
            }
        }
    }
    if (printClassDocstring)
        printClassDocstring = false;
    // This is outside the clean check so a source block will always
    // be compilable, even if decompylation failed.
    if (clean->nodes().size() == 0 && !code.isIdent(mod->code()))
        clean->append(new ASTKeyword(ASTKeyword::KW_PASS));

    bool part1clean = cleanBuild;
    const bool enclosing_generator = inPython2Generator;
    inPython2Generator = mod->verCompare(2, 7) == 0 && (code->flags() & PycCode::CO_GENERATOR);

    if (printDocstringAndGlobals) {
        if (code->consts()->size())
            print_docstring(code->getConst(0), cur_indent + 1, mod, pyc_output);
        if (mod->verCompare(2, 7) == 0)
            print_unused_cells(*code, mod, pyc_output);

        if (!code->getGlobals().empty())
            clean->insert(clean->nodes().begin(), new ASTGlobal(code->getGlobals()));
        printDocstringAndGlobals = false;
    } else if (mod->verCompare(2, 7) == 0 && !inLambda && !code->getGlobals().empty()) {
        // The docstring was emitted above. Keep future imports first.
        auto first = clean->nodes().begin();
        for (; first != clean->nodes().end(); ++first) {
            const auto store = first->try_cast<ASTStore>();
            const auto import = (store ? store->src() : *first).try_cast<ASTImport>();
            if (!import || import->level() > 0 ||
                import->name().type() != ASTNode::NODE_NAME ||
                !import->name().cast<ASTName>()->name()->isEqual("__future__"))
                break;
        }
        clean->insert(first, new ASTGlobal(code->getGlobals()));
    }

    if (preserve_gap && module_scope) {
        if (module_doc)
            print_optimizer_gap(pyc_output);
        else
            clean->set_line_gap();
    }
    if (mod->verCompare(2, 7) == 0 && inLambda && code->name()->isEqual("<lambda>") &&
        clean->nodes().size() > 1) {
        print_src(lambda_expression(clean->nodes()), mod, pyc_output);
    } else {
        print_src(source, mod, pyc_output);
    }

    if (gap_in_lambda)
        pyc_output << ')';
    if (!cleanBuild || !part1clean) {
        start_line(cur_indent, pyc_output);
        pyc_output << "# WARNING: Decompyle incomplete\n";
    }

    inPython2Generator = enclosing_generator;
    code_seen.erase((PycCode *)code);
}

// nxscriptpp embedding: restore per-script globals between sequential calls,
// including when a previous decompilation threw before normal cleanup.
void reset_decompiler_state() noexcept
{
    cleanBuild = true;
    inLambda = false;
    inPython2Generator = false;
    printDocstringAndGlobals = false;
    printClassDocstring = true;
    cur_indent = -1;
    node_seen.clear();
    code_seen.clear();
}
