cmake_minimum_required(VERSION 3.12)
project(pycdcplus LANGUAGES CXX)

# Embedding defaults to the library only; standalone builds retain both tools.
set(pycdcplus_standalone OFF)
if(CMAKE_SOURCE_DIR STREQUAL CMAKE_CURRENT_SOURCE_DIR)
    set(pycdcplus_standalone ON)
endif()
option(PYCDCPLUS_BUILD_TOOLS "Build the pycdc and pycdas command-line tools" ${pycdcplus_standalone})
option(PYCDCPLUS_WARNINGS_AS_ERRORS "Treat library warnings as errors" OFF)
option(ENABLE_BLOCK_DEBUG "Enable block debugging" OFF)
option(ENABLE_STACK_DEBUG "Enable stack debugging" OFF)

add_library(pycdc_embed STATIC
    ASTree.cpp
    ASTNode.cpp
    bytecode.cpp
    data.cpp
    pyc_code.cpp
    pyc_module.cpp
    pyc_numeric.cpp
    pyc_object.cpp
    pyc_sequence.cpp
    pyc_string.cpp
    bytes/python_1_0.cpp
    bytes/python_1_1.cpp
    bytes/python_1_3.cpp
    bytes/python_1_4.cpp
    bytes/python_1_5.cpp
    bytes/python_1_6.cpp
    bytes/python_2_0.cpp
    bytes/python_2_1.cpp
    bytes/python_2_2.cpp
    bytes/python_2_3.cpp
    bytes/python_2_4.cpp
    bytes/python_2_5.cpp
    bytes/python_2_6.cpp
    bytes/python_2_7.cpp
    bytes/python_3_0.cpp
    bytes/python_3_1.cpp
    bytes/python_3_2.cpp
    bytes/python_3_3.cpp
    bytes/python_3_4.cpp
    bytes/python_3_5.cpp
    bytes/python_3_6.cpp
    bytes/python_3_7.cpp
    bytes/python_3_8.cpp
    bytes/python_3_9.cpp
    bytes/python_3_10.cpp
    bytes/python_3_11.cpp
    bytes/python_3_12.cpp
    bytes/python_3_13.cpp
)
add_library(Pycdc::Pycdc ALIAS pycdc_embed)
# Preserve the upstream CMake target name for existing consumers.
add_library(pycxx ALIAS pycdc_embed)
target_compile_features(pycdc_embed PUBLIC cxx_std_17)
set_target_properties(pycdc_embed PROPERTIES CXX_EXTENSIONS OFF)
target_include_directories(pycdc_embed SYSTEM PUBLIC
    "$<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}>")
if(ENABLE_BLOCK_DEBUG)
    target_compile_definitions(pycdc_embed PRIVATE BLOCK_DEBUG)
endif()
if(ENABLE_STACK_DEBUG)
    target_compile_definitions(pycdc_embed PRIVATE STACK_DEBUG)
endif()
if(MSVC)
    target_compile_definitions(pycdc_embed PRIVATE _CRT_SECURE_NO_WARNINGS)
    target_compile_options(pycdc_embed PRIVATE /W4)
    if(PYCDCPLUS_WARNINGS_AS_ERRORS)
        target_compile_options(pycdc_embed PRIVATE /WX)
    endif()
elseif(CMAKE_CXX_COMPILER_ID MATCHES "GNU|Clang")
    target_compile_options(pycdc_embed PRIVATE -Wall -Wextra -Wno-error=shadow)
    if(PYCDCPLUS_WARNINGS_AS_ERRORS)
        target_compile_options(pycdc_embed PRIVATE -Werror)
    endif()
endif()

if(PYCDCPLUS_BUILD_TOOLS)
    add_executable(pycdas pycdas.cpp)
    target_link_libraries(pycdas PRIVATE Pycdc::Pycdc)
    add_executable(pycdc pycdc.cpp)
    target_link_libraries(pycdc PRIVATE Pycdc::Pycdc)
    if(MSVC)
        target_compile_definitions(pycdas PRIVATE _CRT_SECURE_NO_WARNINGS)
        target_compile_definitions(pycdc PRIVATE _CRT_SECURE_NO_WARNINGS)
    endif()
    install(TARGETS pycdas pycdc RUNTIME DESTINATION bin)
    find_package(Python3 3.6 COMPONENTS Interpreter)
    if(Python3_FOUND)
        add_custom_target(check
            COMMAND "${Python3_EXECUTABLE}" "${CMAKE_CURRENT_SOURCE_DIR}/tests/run_tests.py"
            WORKING_DIRECTORY "$<TARGET_FILE_DIR:pycdc>")
        add_dependencies(check pycdc)
    endif()
endif()
