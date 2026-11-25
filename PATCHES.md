# Migrated nxscriptpp repairs

These changes were modified for nxscriptpp and transferred to pycdcplus on
2026-11-25. Each row is one independent commit, in dependency order, on top of
upstream `b4289760970dbc399684f1e155ec6d1ea1cc787e`.

| Order | Commit | Change |
| --- | --- | --- |
| 1 | `a44ca7580183` | Read pyc modules from memory-backed data |
| 2 | `2ade42ad178d` | Throw on truncated reads and validate buffer lengths |
| 3 | `b512e78e640f` | Expose reset of per-script decompiler state |
| 4 | `bb2b76c3fc82` | Render numeric constants without losing type or precision |
| 5 | `439bff3588c3` | Model Python 2.7 closure captures before default arguments |
| 6 | `fd9aff8d98ee` | Reject empty AST block stack accesses with exceptions |
| 7 | `a9a0c00fbde3` | Reconstruct Python 2.7 decorated class declarations |
| 8 | `91a1104ab01e` | Preserve real instructions after conditional returns |
| 9 | `52a153688a89` | Preserve Python 2.7 relative import levels |
| 10 | `29d5a4c4711c` | Retain local global and closure from-import bindings |
| 11 | `ea546cdc2f84` | Fold tested conditions using actual Python 2.7 branch edges |
| 12 | `f81b5d7d0ff8` | Retain terminal elif alternate arms and common joins |
| 13 | `a76be4b39c15` | Reconstruct value-producing Python 2.7 short circuits |
| 14 | `05ec1d17e106` | Preserve real break statements during loop cleanup |
| 15 | `cbce9a4f247b` | Preserve the sole None expression in Python 2.7 lambdas |

The migration mechanically replayed the original CMake transformations into a
clean source snapshot before committing. Every resulting upstream source file
matched nxscriptpp's previously tested extracted build byte-for-byte. The numeric
renderer header was also copied exactly. No additional algorithm fixes were
mixed into this transfer. These commits contain the final existing repairs,
including subsequent corrections, rather than recreating obsolete intermediate
implementations from earlier experiments.

The numeric renderer requires C++17; that requirement travels with its commit.
The branch-edge commit introduces join accessors needed by the later elif repair.
A separate build commit exposes the static library and optional standalone tools.
A separate documentation commit records this provenance and embedding contract.
Existing upstream authorship and license notices are preserved.

## Scope and validation

The original nxscriptpp regressions cover lossless numerics, closures, decorators,
relative imports, Boolean values, loop breaks, None lambdas and native verification.
The benchmark infrastructure, Python 2.7.3 compiler/verifier, fallback decompiler,
corpus manifests and application-specific adapter remain in nxscriptpp. They are
not new dependencies of this fork.

The inherited upstream token-comparison suite predates the changed numeric
spellings. Token differences alone do not establish a semantic regression; the
nxscriptpp native compile/verification suites are the integration acceptance check.

Further Python 2.7 exception-handler work discussed in upstream PR #578 is a
future target and is not included in this migration.

## Python 2.7 terminal exception handlers

Close an active except arm when it returns or raises, restoring the saved stack
for the next handler selection. At END_FINALLY, handle a container whose terminal
handlers have already been attached, retaining its else region or shared join.
All behavioral changes are limited to Python 2.7. Existing conditional-return
lookahead remains unchanged; this patch does not broadly skip dead instructions.

Reference: https://github.com/zrax/pycdc/pull/578 (including its review discussion).
The implementation adapts the handler-exit and container cases; it does not
import the PR's entire patch or its broad instruction-consumption loop.

The terminal_handlers fixture covers typed/bare handlers, return, raise, nested
handlers and an else continuation. Its token expectation flattens an else after
returning handlers, which native compile/verification confirms is equivalent.
The compiled fixture is produced by CPython 2.7.3. Seven additional native verifier
round trips, including finally, are exercised in nxscriptpp's pycdc regression
suite. Corpus audit results remain in nxscriptpp.
