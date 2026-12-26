#
# Kernel settings for the experiments. Adapted from
# projects/sel4-tutorials/settings.cmake:
# Copyright 2018, Data61, CSIRO (ABN 41 687 119 230)
#
# SPDX-License-Identifier: BSD-2-Clause
#
# EXPERIMENT_PLATFORM is pc99, zynqmp, zynqmp-el1 (without hypervisor support),
# bcm2711 (Raspberry Pi 4) or spike, and EXPERIMENT_MCS is ON or OFF. All are debug kernels, so none is a configuration that the seL4 proofs cover.

include_guard(GLOBAL)

file(GLOB project_modules ${SEL4_WORKSPACE}/projects/*)
list(
  APPEND
    CMAKE_MODULE_PATH
    ${SEL4_WORKSPACE}/kernel
    ${SEL4_WORKSPACE}/tools/seL4/cmake-tool/helpers/
    ${SEL4_WORKSPACE}/tools/seL4/elfloader-tool/
    ${project_modules})

include(application_settings)

if(EXPERIMENT_PLATFORM STREQUAL "pc99")
  set(KernelArch "x86" CACHE STRING "" FORCE)
  set(KernelPlatform "pc99" CACHE STRING "" FORCE)
  set(KernelSel4Arch "x86_64" CACHE STRING "" FORCE)
elseif(EXPERIMENT_PLATFORM MATCHES "^zynqmp")
  # The board and hypervisor setting of configs/AARCH64_zynqmp_verified.cmake.
  set(KernelArch "arm" CACHE STRING "" FORCE)
  set(KernelPlatform "zynqmp" CACHE STRING "" FORCE)
  set(KernelARMPlatform "zcu102" CACHE STRING "" FORCE)
  set(KernelSel4Arch "aarch64" CACHE STRING "" FORCE)
  if(EXPERIMENT_PLATFORM STREQUAL "zynqmp")
    set(KernelArmHypervisorSupport ON CACHE BOOL "" FORCE)
  endif()
  ApplyData61ElfLoaderSettings(${KernelPlatform} ${KernelSel4Arch})
elseif(EXPERIMENT_PLATFORM STREQUAL "bcm2711")
  # The board and hypervisor setting of configs/AARCH64_bcm2711_verified.cmake, with
  # the 2 GB of memory that QEMU's raspi4b has.
  set(RPI4_MEMORY "2048" CACHE STRING "" FORCE)
  set(KernelArch "arm" CACHE STRING "" FORCE)
  set(KernelPlatform "bcm2711" CACHE STRING "" FORCE)
  set(KernelSel4Arch "aarch64" CACHE STRING "" FORCE)
  set(KernelArmHypervisorSupport ON CACHE BOOL "" FORCE)
  ApplyData61ElfLoaderSettings(${KernelPlatform} ${KernelSel4Arch})
elseif(EXPERIMENT_PLATFORM STREQUAL "spike")
  # Not a board that l4v covers. RISC-V boots through OpenSBI; see README.md.
  set(KernelArch "riscv" CACHE STRING "" FORCE)
  set(KernelPlatform "spike" CACHE STRING "" FORCE)
  set(KernelSel4Arch "riscv64" CACHE STRING "" FORCE)
  set(OPENSBI_PATH "${SEL4_WORKSPACE}/opensbi" CACHE STRING "" FORCE)
else()
  message(FATAL_ERROR "EXPERIMENT_PLATFORM must be pc99, zynqmp, zynqmp-el1, bcm2711 or spike")
endif()
set(KernelIsMCS ${EXPERIMENT_MCS} CACHE BOOL "" FORCE)
include(${SEL4_WORKSPACE}/kernel/configs/seL4Config.cmake)

set(KernelRootCNodeSizeBits 16 CACHE STRING "")
set(KernelNumDomains 1 CACHE STRING "" FORCE)
set(LibSel4PlatSupportUseDebugPutChar true CACHE BOOL "" FORCE)
set(LibSel4MuslcSysDebugHalt FALSE CACHE BOOL "" FORCE)

ApplyCommonReleaseVerificationSettings(FALSE FALSE)
ApplyCommonSimulationSettings(${KernelSel4Arch})
