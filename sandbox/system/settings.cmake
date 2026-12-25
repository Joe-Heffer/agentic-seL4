#
# Kernel and platform settings for the sandbox image. Adapted from
# projects/sel4-tutorials/settings.cmake:
# Copyright 2018, Data61, CSIRO (ABN 41 687 119 230)
#
# SPDX-License-Identifier: BSD-2-Clause
#
# This is a debug kernel for x86-64, chosen for the first implementation because
# it boots in QEMU. No seL4 integrity or confidentiality proof covers it. The
# reference design uses AArch64 without MCS (docs/spec/sandbox.md).

include_guard(GLOBAL)

if(NOT SEL4_WORKSPACE)
  message(FATAL_ERROR "Set SEL4_WORKSPACE to the directory that scripts/sel4.sh fetch filled")
endif()

file(GLOB project_modules ${SEL4_WORKSPACE}/projects/*)
list(
  APPEND
    CMAKE_MODULE_PATH
    ${SEL4_WORKSPACE}/kernel
    ${SEL4_WORKSPACE}/tools/seL4/cmake-tool/helpers/
    ${SEL4_WORKSPACE}/tools/seL4/elfloader-tool/
    ${project_modules})

include(application_settings)

set(KernelArch "x86" CACHE STRING "" FORCE)
set(KernelPlatform "pc99" CACHE STRING "" FORCE)
set(KernelSel4Arch "x86_64" CACHE STRING "" FORCE)
include(${SEL4_WORKSPACE}/kernel/configs/seL4Config.cmake)

set(KernelRootCNodeSizeBits 16 CACHE STRING "")
set(KernelNumDomains 1 CACHE STRING "" FORCE)
set(LibSel4PlatSupportUseDebugPutChar true CACHE BOOL "" FORCE)
set(LibSel4MuslcSysDebugHalt FALSE CACHE BOOL "" FORCE)

ApplyCommonReleaseVerificationSettings(FALSE FALSE)
ApplyCommonSimulationSettings(${KernelSel4Arch})
