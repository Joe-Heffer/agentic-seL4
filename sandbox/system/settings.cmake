#
# Kernel and platform settings for the sandbox image. Adapted from
# projects/sel4-tutorials/settings.cmake:
# Copyright 2018, Data61, CSIRO (ABN 41 687 119 230)
#
# SPDX-License-Identifier: BSD-2-Clause
#
# AGENTIC_PLATFORM is pc99 (x86-64, the first implementation) or bcm2711 (AArch64 on a
# Raspberry Pi 4, the reference design in docs/spec/sandbox.md). Both are debug kernels
# without MCS, so no seL4 integrity or confidentiality proof covers either.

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

set(AGENTIC_PLATFORM "pc99" CACHE STRING "pc99 or bcm2711")
if(AGENTIC_PLATFORM STREQUAL "pc99")
  set(KernelArch "x86" CACHE STRING "" FORCE)
  set(KernelPlatform "pc99" CACHE STRING "" FORCE)
  set(KernelSel4Arch "x86_64" CACHE STRING "" FORCE)
elseif(AGENTIC_PLATFORM STREQUAL "bcm2711")
  # The board and hypervisor setting of configs/AARCH64_bcm2711_verified.cmake, with
  # the 2 GB of memory that QEMU's raspi4b has.
  set(RPI4_MEMORY "2048" CACHE STRING "" FORCE)
  set(KernelArch "arm" CACHE STRING "" FORCE)
  set(KernelPlatform "bcm2711" CACHE STRING "" FORCE)
  set(KernelSel4Arch "aarch64" CACHE STRING "" FORCE)
  set(KernelArmHypervisorSupport ON CACHE BOOL "" FORCE)
  ApplyData61ElfLoaderSettings(${KernelPlatform} ${KernelSel4Arch})
else()
  message(FATAL_ERROR "AGENTIC_PLATFORM must be pc99 or bcm2711")
endif()
include(${SEL4_WORKSPACE}/kernel/configs/seL4Config.cmake)

set(KernelRootCNodeSizeBits 16 CACHE STRING "")
set(KernelNumDomains 1 CACHE STRING "" FORCE)
set(LibSel4PlatSupportUseDebugPutChar true CACHE BOOL "" FORCE)
set(LibSel4MuslcSysDebugHalt FALSE CACHE BOOL "" FORCE)

ApplyCommonReleaseVerificationSettings(FALSE FALSE)
ApplyCommonSimulationSettings(${KernelSel4Arch})
