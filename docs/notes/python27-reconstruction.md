# Python 2.7 reconstruction notes

The fork's Git history is the detailed record of fixes. These notes summarize
the code paths and distinctions that repeatedly mattered when diagnosing new
failures. [Migration and patch history](../../PATCHES.md)

## Where to start in the fork

| Code | Role |
| --- | --- |
| `data.*`, `pyc_module.*`, `pyc_code.*` | Byte readers, version and marshal decoding, constants and nested code objects. The embedder uses a fresh memory-backed `PycModule` for each script. |
| `bytecode.*`, `bytes/python_2_7.cpp` | Map Python 2.7 byte values to the internal opcodes and decode operands. Use `pycdas` for offsets, original targets, and resolved operands. |
| `ASTree.cpp` → `build_code` | Walk decoded instructions and simulate values. `stack` is the current operand stack, `stack_hist` keeps saved snapshots, and `blocks` and `curblock` track the source suite being built. `BuildFromCode` is the public entry. |
| `ASTNode.*`, `FastStack.h` | AST node types, block ownership, and stack representation. Distinguish the emitter's representation of literal `None` from a missing operand. |
| `ASTree.cpp` → `decompyle`, `print_src`, `print_ordered`, `print_condition` | Render the AST, nested code and special forms. If the AST is correct, look here for missing parentheses, code emitted under the wrong scope, changed types and optimizer-sensitive layout. |
| `pyc_numeric.cpp`, `numeric_render.h`, `pyc_string.cpp` | Typed constants and lossless source rendering. Use these when a candidate differs only in a literal, including docstrings. |
| `pyc_module.h` → `ScopeLayout` | Default and alternate render choices reported to the embedder. An app candidate can choose a layout for a particular scope and still verifies as a complete module. |

`ENABLE_BLOCK_DEBUG` and `ENABLE_STACK_DEBUG` expose a low-level trace in a
standalone fork build. The trace gives the instruction offset, saved stack
depth, and current block with its end offset. For a failed join, inspect the
values on the operand stack and identify which source suite owns the separator.
The embedding adapter resets shared rendering state even after an exception.
Probe with a fresh process when diagnosing a crash. Checked stack operations
turn invalid internal state into recoverable errors. A stack error still needs
a root cause in the reconstruction.

## Patterns solved repeatedly

### Branch ownership and loop exits

Python 2.7's peephole pass can thread jumps through a shared destination. Two
jumps can ultimately reach the same block and still terminate different
source suites. Track the raw target, its resolved destination, and the owner
of the separator. `forward_destination`, `loop_tail_join`, and
`threads_to_loop_head` are useful places to start. Check the lexical boundary
and saved stack before popping a suite. Inspect instructions following a
`return` or `raise` for enclosing delimiters and source-only statements.

For loop tails, distinguish the iterator head, normal exhaustion/`POP_BLOCK`,
`break` exit, user-written `continue`, and an outer loop reached through the
inner exit. A conditional jump directly to `FOR_ITER` does not end the for
suite. A constant-true loop may need its final backedge to locate the body.
Changes here frequently regress an unrelated script with the same final
branch target, so replay earlier success cases with nested loops and `else`.
Representative fixes include `f911c7e`, `956612f`, `da2ddf7`, and `62c9aca`.

### Boolean tests, conditional values, and comprehension flow

Consuming tests (`POP_JUMP_IF_*`) and value-producing short circuits
(`JUMP_IF_*_OR_POP`) differ on the taken edge. The latter can keep the operand
on the stack. A custom Python object's truth value can change between calls,
so preserving the count and order of truth tests matters. Only use Boolean
identities that preserve those observations for the proven operand type.
`find_test_condition` and its bounded lookahead match intermediate predicate
edges and the final true/false destinations. Confirm which branch leaves a
value for a ternary, a return, a dict item, or a loop iterator before treating
it as a statement suite. Comparison-chain cleanup has `ROT_TWO` followed by
`POP_TOP`. `ROT_TWO` can also occur before redirected print, with different
semantics. Comprehension filters reject to the current iterator. A nested
comprehension can have a different exhaustion edge from its enclosing loop.
Representative fixes include `a76be4b`, `c51c37b`, `609ca0a`, `1a5bac0`,
`b510a39`, and `f1f8d2a`.

### Exceptions and cleanup

Track four edges independently when present: protected-body success, handler
match failure, handler exit, and the surrounding suite's join. A typed
handler can fail into a bare handler even when its own body returns or raises.
`POP_BLOCK`, `END_FINALLY`, and `WITH_CLEANUP` constrain which snapshots can
be restored. A true `try/else` is entered only from the successful protected
body. A continuation reached by completed handlers belongs after the statement.
When a nested try finishes at an outer handler or `elif` separator, attach
the completed inner container before consuming the enclosing delimiter.
Representative fixes include `a97b66f`, `3cce1e9`, `54eb503`, `99509ed`,
`479da80`, and `f75493c`.

### Closures, stack rotations, and literals

- Match each nested function's captured binding, including cell/free role.
  Comparing slot numbers or sorted closure names alone loses the association
  between a capture tuple and its callee. In old bytecode an optimized-away
  statement may have left a legitimate cell or local behind.
- `ROT_TWO`/`ROT_THREE` may implement parallel assignment. Keep target order
  and evaluation order, including nested unpacking, chained assignment, slices
  and computed targets. A tuple-build/unpack rewrite requires specific operand
  counts and proof that no branch enters the rewritten region.
- Exact constant types and values matter. Keep function/class/module
  docstrings, whitespace, byte vs. Unicode literals, signed zero, full float
  precision, and lone surrogates. Python 2 unmarshals legacy `TYPE_INT64` as
  `long` on Windows because its C `long` is 32-bit. The fork emits the
  appropriate literal on each host. See `bb2b76c`, `38d73c9`, and `07e71f8`.

### When formatting changes the compiler output

CPython 2.7.3 bypasses its peephole pass for a code scope when its line table
contains a byte delta of 255. Very long dict, tuple, argument or default lists
can introduce or erase a bytecode-address gap. Extra blank lines may create
a source-line gap in an enclosing scope. Effects include folding literal
shifts or formatting operations, replacing name loads, removing operations
after returns, and changing jump layout. Inspect the original `co_lnotab` and
both child and parent code before changing how a candidate is laid out.

The fork has verified alternatives for ambiguous source shapes. It can keep
literal operations via a local layout and keep an original gap without
changing the parent's optimizer mode. Most inputs should stay on the default
render. Use scoped alternatives where one default cannot serve both shapes,
and keep the full compile-and-verify step. Representative fixes include
`2ab34ec`, `cbc7e6c`, `e613189`, `af6c4d8`, and `65217b9`.

## Triage rules worth keeping

Compile a minimized reproduction with the same CPython 2.7.3 runtime as the
embedder. Compare original and rebuilt bytecode from the innermost failing
scope. An exception's text is a starting point. For instance, a pycdc
"truncated input" exception previously came from internal branch lookahead
on well-formed bytecode. Validate instruction and jump boundaries, and inspect
stack heights at a suspicious join. A stdlib or fallback source file with a
verified output can serve as a reference for expected Python structure.

Prioritize recurring failed bytecode shapes and regression cases. Source review
also exposed real mistakes when the opcode dispatcher, stack effect and
emitter disagreed. Useful reduced shapes include `yield` with a resumed value,
`exec` with a membership expression, slice stores in a chained assignment,
and a value conditional inside a `for` or `while` header.

Keep structural uncertainty in the verifier's `inconclusive` result. A change
that admits a new equivalence needs a counterexample test for altered
evaluation order, bindings, types, or jump entry as applicable. Token fixtures
are useful for reporting printer regressions. The app's native CPython 2.7.3
compile-and-verify tests cover cases where valid source spellings differ.
