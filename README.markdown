# pycdcplus

An independently maintained fork of [zrax/pycdc](https://github.com/zrax/pycdc),
with source-level decompiler repairs originally developed for nxscriptpp.
The upstream Git history, GPLv3 license and author credits are retained below.

The initial migration on 2026-11-25 starts at upstream commit
`b4289760970dbc399684f1e155ec6d1ea1cc787e`. Fifteen separate commits reproduce the
previously tested source transformations; see [PATCHES.md](PATCHES.md).
Python 2.7 behavioral repairs retain their version guards. This fork does not
claim complete decompilation of every supported bytecode version.

## Build

Requires CMake 3.12+, a C++17 compiler and standard library with floating-point
`to_chars` / `from_chars` support. No Python interpreter is needed for the native
library or command-line tools. A Python 3 interpreter enables the inherited
upstream token-comparison `check` target.

```sh
cmake -S . -B build -DCMAKE_BUILD_TYPE=Release
cmake --build build --parallel 1
```

Both `pycdc` and `pycdas` are built by default for standalone builds. When embedded
through `add_subdirectory` / FetchContent, only the static library is built by
default. Override `PYCDCPLUS_BUILD_TOOLS` to choose explicitly.

```cmake
add_subdirectory(path/to/pycdcplus)
target_link_libraries(your_app PRIVATE Pycdc::Pycdc)
```

`pycdc_embed` is the concrete static-library target; `pycxx` remains a CMake alias
for consumers of the upstream target name. Build flags and include directories
are scoped to targets. `PYCDCPLUS_WARNINGS_AS_ERRORS` optionally enables strict
warnings. The existing block/stack debugging options remain available.

## Embedding contract

The library includes the marshal loader, opcode tables, AST builder and source
renderer. `PycModule::loadFromData(PycData&)` accepts an in-memory pyc reader;
`decompyle(module.code(), &module, output_stream)` writes source to a stream.
Invalid/truncated reads and checked AST block failures throw C++ exceptions.
When writing Python 2.7 source that contains non-ASCII characters, add a UTF-8
encoding declaration. The standalone CLI adds this declaration for Python 2.7.

Calls within a process must be serialized. Decompiler state is process-global:
call `reset_decompiler_state()` before and after each decompilation, including
exceptional exits (an RAII guard is appropriate). Keep each module and its reader
alive for the call and recreate module data per input. Native crashes still
require process isolation; these changes do not make arbitrary malformed input safe.

Decompilation does not itself prove correctness. The nxscriptpp consumer retains
its compile/verify/fallback pipeline and corpus audits in its own repository.
The standalone CLI does not perform that verification.

## Upstream documentation and credits

# Decompyle++ 
***A Python Byte-code Disassembler/Decompiler***

Decompyle++ aims to translate compiled Python byte-code back into valid
and human-readable Python source code. While other projects have achieved
this with varied success, Decompyle++ is unique in that it seeks to
support byte-code from any version of Python.

Decompyle++ includes both a byte-code disassembler (pycdas) and a 
decompiler (pycdc).

As the name implies, Decompyle++ is written in C++.
If you wish to contribute, please fork us on github at 
https://github.com/zrax/pycdc

## Building Decompyle++
* Generate a project or makefile with [CMake](http://www.cmake.org) (See CMake's documentation for details)
  * The following options can be passed to CMake to control debug features:

    | Option | Description |
    | --- | --- |
    | `-DCMAKE_BUILD_TYPE=Debug` | Produce debugging symbols |
    | `-DENABLE_BLOCK_DEBUG=ON` | Enable block debugging output |
    | `-DENABLE_STACK_DEBUG=ON` | Enable stack debugging output |

* Build the generated project or makefile
  * For projects (e.g. MSVC), open the generated project file and build it
  * For makefiles, just run `make`
  * To run tests (on \*nix or MSYS), run `make check JOBS=4` (optional
    `FILTER=xxxx` to run only certain tests)

## Usage
**To run pycdas**, the PYC Disassembler:
`./pycdas [PATH TO PYC FILE]`
The byte-code disassembly is printed to stdout.

**To run pycdc**, the PYC Decompiler: 
`./pycdc [PATH TO PYC FILE]`
The decompiled Python source is printed to stdout.
Any errors are printed to stderr.

**Marshalled code objects**:
Both tools support Python marshalled code objects, as output from `marshal.dumps(compile(...))`.

To use this feature, specify `-c -v <version>` on the command line - the version must be specified as the objects themselves do not contain version metadata.

## Authors, Licence, Credits
Decompyle++ is the work of Michael Hansen and Darryl Pogue.

Additional contributions from:
* charlietang98
* Kunal Parmar
* Olivier Iffrig
* Zlodiy

It is released under the terms of the GNU General Public License, version 3;
See LICENSE file for details.
