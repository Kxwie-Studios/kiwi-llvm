cmake_minimum_required(VERSION 3.20)
project(KiwiLlvmPass VERSION 2.2.0 LANGUAGES C CXX)

set(CMAKE_CXX_STANDARD 17)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)

find_package(LLVM REQUIRED CONFIG)
message(STATUS "Found LLVM ${LLVM_PACKAGE_VERSION} in ${LLVM_DIR}")

list(APPEND CMAKE_MODULE_PATH "${LLVM_CMAKE_DIR}")
include(AddLLVM OPTIONAL)

separate_arguments(LLVM_DEFINITIONS_LIST NATIVE_COMMAND ${LLVM_DEFINITIONS})

set(KIWI_LLVM_PLUGIN_HOST_LIB "" CACHE FILEPATH
    "Path to host tool import library (.lib) when LLVM_EXPORT_SYMBOLS_FOR_PLUGINS=ON on Windows")
set(KIWI_LLVM_PLUGIN_TOOL "" CACHE STRING
    "Host LLVM tool target (e.g. opt or clang) for PLUGIN_TOOL on Windows")

set(KIWI_LLVM_SOURCES
  src/PassConfig.cpp
  src/ObfUtils.cpp
  src/Plugin.cpp
  src/passes/BasicBlockSplitPass.cpp
  src/passes/StringEncryptionPass.cpp
  src/passes/DataObfuscationPass.cpp
  src/passes/FunctionMergePass.cpp
  src/passes/AntiDecompilerPass.cpp
  src/passes/VirtualizationPass.cpp
  src/passes/BogusControlFlowPass.cpp
  src/passes/ControlFlowFlatteningPass.cpp
  src/passes/IndirectBranchPass.cpp
  src/passes/IndirectCallPass.cpp
  src/passes/GepObfuscationPass.cpp
  src/passes/CompareObfuscationPass.cpp
  src/passes/ConstantBlindingPass.cpp
  src/passes/MbaSubstitutionPass.cpp
)

add_library(KiwiLlvmPass MODULE ${KIWI_LLVM_SOURCES})

target_include_directories(KiwiLlvmPass PRIVATE
  "${CMAKE_CURRENT_SOURCE_DIR}/include"
  ${LLVM_INCLUDE_DIRS}
)
target_compile_definitions(KiwiLlvmPass PRIVATE
  ${LLVM_DEFINITIONS_LIST}
  KIWI_LLVM_VERSION="v${PROJECT_VERSION}"
)

if(MSVC)
  target_compile_options(KiwiLlvmPass PRIVATE /W4 /Zc:__cplusplus)
  set_target_properties(KiwiLlvmPass PROPERTIES WINDOWS_EXPORT_ALL_SYMBOLS OFF)
  target_link_options(KiwiLlvmPass PRIVATE "/EXPORT:llvmGetPassPluginInfo")
else()
  target_compile_options(KiwiLlvmPass PRIVATE -Wall -Wextra -Wno-unused-parameter -fvisibility=hidden)
endif()

if(NOT LLVM_ENABLE_RTTI)
  if(MSVC)
    target_compile_options(KiwiLlvmPass PRIVATE /GR-)
  else()
    target_compile_options(KiwiLlvmPass PRIVATE -fno-rtti)
  endif()
endif()

if(WIN32)
  if(LLVM_LINK_LLVM_DYLIB AND TARGET LLVM)
    target_link_libraries(KiwiLlvmPass PRIVATE LLVM)
  elseif(LLVM_EXPORT_SYMBOLS_FOR_PLUGINS)
    if(KIWI_LLVM_PLUGIN_HOST_LIB)
      target_link_libraries(KiwiLlvmPass PRIVATE "${KIWI_LLVM_PLUGIN_HOST_LIB}")
    elseif(KIWI_LLVM_PLUGIN_TOOL AND TARGET "${KIWI_LLVM_PLUGIN_TOOL}")
      target_link_libraries(KiwiLlvmPass PRIVATE "${KIWI_LLVM_PLUGIN_TOOL}")
    else()
      message(FATAL_ERROR
        "Pass -DKIWI_LLVM_PLUGIN_HOST_LIB=<path-to-host.lib> or -DKIWI_LLVM_PLUGIN_TOOL=<target>.")
    endif()
  else()
    message(FATAL_ERROR
      "Configure LLVM with -DLLVM_LINK_LLVM_DYLIB=ON or -DLLVM_EXPORT_SYMBOLS_FOR_PLUGINS=ON.")
  endif()
elseif(APPLE)
  set_target_properties(KiwiLlvmPass PROPERTIES SUFFIX ".dylib")
  if(LLVM_LINK_LLVM_DYLIB AND TARGET LLVM)
    target_link_libraries(KiwiLlvmPass PRIVATE LLVM)
  else()
    target_link_options(KiwiLlvmPass PRIVATE "-undefined" "dynamic_lookup")
  endif()
else()
  if(LLVM_LINK_LLVM_DYLIB AND TARGET LLVM)
    target_link_libraries(KiwiLlvmPass PRIVATE LLVM)
  endif()
endif()
