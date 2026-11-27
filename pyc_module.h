#ifndef _PYC_MODULE_H
#define _PYC_MODULE_H

#include "pyc_code.h"
#include <string_view>
#include <vector>

class PycData;

enum PycMagic {
    MAGIC_1_0 = 0x00999902,
    MAGIC_1_1 = 0x00999903, /* Also covers 1.2 */
    MAGIC_1_3 = 0x0A0D2E89,
    MAGIC_1_4 = 0x0A0D1704,
    MAGIC_1_5 = 0x0A0D4E99,
    MAGIC_1_6 = 0x0A0DC4FC,

    MAGIC_2_0 = 0x0A0DC687,
    MAGIC_2_1 = 0x0A0DEB2A,
    MAGIC_2_2 = 0x0A0DED2D,
    MAGIC_2_3 = 0x0A0DF23B,
    MAGIC_2_4 = 0x0A0DF26D,
    MAGIC_2_5 = 0x0A0DF2B3,
    MAGIC_2_6 = 0x0A0DF2D1,
    MAGIC_2_7 = 0x0A0DF303,

    MAGIC_3_0 = 0x0A0D0C3A,
    MAGIC_3_1 = 0x0A0D0C4E,
    MAGIC_3_2 = 0x0A0D0C6C,
    MAGIC_3_3 = 0x0A0D0C9E,
    MAGIC_3_4 = 0x0A0D0CEE,
    MAGIC_3_5 = 0x0A0D0D16,
    MAGIC_3_5_3 = 0x0A0D0D17,
    MAGIC_3_6 = 0x0A0D0D33,
    MAGIC_3_7 = 0x0A0D0D42,
    MAGIC_3_8 = 0x0A0D0D55,
    MAGIC_3_9 = 0x0A0D0D61,
    MAGIC_3_10 = 0x0A0D0D6F,
    MAGIC_3_11 = 0x0A0D0DA7,
    MAGIC_3_12 = 0x0A0D0DCB,
    MAGIC_3_13 = 0x0A0D0DF3,

    INVALID = 0,
};

class PycModule {
public:
    enum LayoutFlag : unsigned {
        fold_branches = 1,
        optimizer_gaps = 2,
        distribute_tests = 4,
        explicit_continues = 8,
        literal_control_flow = 16,
    };
    struct LayoutPreference {
        int first_line;
        std::string_view name;
        unsigned flags;
    };
    void set_scope_layouts(const LayoutPreference* preferences, std::size_t size)
    {
        _scope_layouts = preferences;
        _scope_layout_count = size;
    }
    class ScopeLayout {
    public:
        ScopeLayout(PycModule& module, const PycCode& code)
            : _module(module), _previous(module._current_layout)
        {
            module._current_layout = nullptr;
            for (std::size_t i = 0; i < module._scope_layout_count; ++i) {
                const auto& preference = module._scope_layouts[i];
                if (preference.first_line == code.firstLine() && preference.name == code.name()->strValue()) {
                    module._current_layout = &preference;
                    break;
                }
            }
        }
        ~ScopeLayout() { _module._current_layout = _previous; }
        ScopeLayout(const ScopeLayout&) = delete;
        ScopeLayout& operator=(const ScopeLayout&) = delete;

    private:
        PycModule& _module;
        const LayoutPreference* _previous;
    };

    PycModule() : m_maj(-1), m_min(-1), m_unicode(false) { }

    void loadFromFile(const char* filename);
    void loadFromData(PycData& input);
    void loadFromMarshalledFile(const char *filename, int major, int minor);
    bool isValid() const { return (m_maj >= 0) && (m_min >= 0); }

    int majorVer() const { return m_maj; }
    int minorVer() const { return m_min; }

    int verCompare(int maj, int min) const
    {
        if (m_maj == maj)
            return m_min - min;
        return m_maj - maj;
    }

    bool isUnicode() const { return m_unicode; }

    bool strIsUnicode() const
    {
        return (m_maj >= 3) || (m_code->flags() & PycCode::CO_FUTURE_UNICODE_LITERALS) != 0;
    }

    bool internIsBytes() const
    {
        return (m_maj < 3) && (m_code->flags() & PycCode::CO_FUTURE_UNICODE_LITERALS) != 0;
    }

    PycRef<PycCode> code() const { return m_code; }

    void intern(PycRef<PycString> str) { m_interns.emplace_back(std::move(str)); }
    PycRef<PycString> getIntern(int ref) const;

    void refObject(PycRef<PycObject> obj) { m_refs.emplace_back(std::move(obj)); }
    PycRef<PycObject> getRef(int ref) const;

    // Python 2.7 can thread a nested suite and a short-circuit form to
    // identical destinations. An embedding caller can verify another layout.
    void prefer_folded_branches() { m_fold_branches = true; }
    bool has_branch_alternative() const { return m_branch_alternative; }
    bool prefer_structured_branch() {
        m_branch_alternative = true;
        return !use_layout(fold_branches, m_fold_branches);
    }

    void prefer_optimizer_gaps() { _preserve_optimizer_gaps = true; }
    bool has_optimizer_gap() const { return _optimizer_gap_seen; }
    bool preserve_optimizer_gap() {
        _optimizer_gap_seen = true;
        return use_layout(optimizer_gaps, _preserve_optimizer_gaps);
    }

    void prefer_distributed_tests() { _distribute_tests = true; }
    bool has_distributed_test() const { return _distributed_test_seen; }
    bool distribute_test() {
        _distributed_test_seen = true;
        return use_layout(distribute_tests, _distribute_tests);
    }

    void prefer_explicit_continues() { _explicit_continues = true; }
    bool has_explicit_continue() const { return _continue_alternative_seen; }
    bool render_explicit_continue() {
        _continue_alternative_seen = true;
        return use_layout(explicit_continues, _explicit_continues);
    }

    void prefer_literal_control_flow() { _literal_control_flow = true; }
    bool has_literal_control_flow() const { return _literal_control_flow_seen; }
    bool render_literal_control_flow() {
        _literal_control_flow_seen = true;
        return use_layout(literal_control_flow, _literal_control_flow);
    }

    static bool isSupportedVersion(int major, int minor);

private:
    void setVersion(unsigned int magic);
    bool use_layout(LayoutFlag flag, bool fallback) const
    {
        return _current_layout ? (_current_layout->flags & flag) != 0 : fallback;
    }

private:
    int m_maj, m_min;
    bool m_unicode;
    bool m_fold_branches = false;
    bool m_branch_alternative = false;
    bool _preserve_optimizer_gaps = false;
    bool _optimizer_gap_seen = false;
    bool _distribute_tests = false;
    bool _distributed_test_seen = false;
    bool _explicit_continues = false;
    bool _continue_alternative_seen = false;
    bool _literal_control_flow = false;
    bool _literal_control_flow_seen = false;
    const LayoutPreference* _scope_layouts = nullptr;
    std::size_t _scope_layout_count = 0;
    const LayoutPreference* _current_layout = nullptr;

    PycRef<PycCode> m_code;
    std::vector<PycRef<PycString>> m_interns;
    std::vector<PycRef<PycObject>> m_refs;
};

#endif
