# The sandbox image. Built by scripts/sel4.sh sandbox-build.

include(${CMAKE_CURRENT_SOURCE_DIR}/settings.cmake)

cmake_minimum_required(VERSION 3.16)
project(agentic-sandbox C ASM)

find_package(seL4 REQUIRED)
find_package(elfloader-tool REQUIRED)
find_package(musllibc REQUIRED)
find_package(util_libs REQUIRED)
find_package(seL4_libs REQUIRED)

sel4_import_kernel()
elfloader_import_project()
musllibc_setup_build_environment_with_sel4runtime()
sel4_import_libsel4()
util_libs_import_libraries()
sel4_libs_import_libraries()

set(SANDBOX ${CMAKE_CURRENT_SOURCE_DIR}/..)
set(PROCESS_LIBS sel4runtime sel4 muslc utils sel4muslcsys sel4platsupport sel4utils sel4debug)

# Every program is compiled with these, and scripts/check_c.py --compile uses them on the host.
# The headers of the seL4 libraries do not pass, so they count as system headers.
file(STRINGS ${SANDBOX}/warnings.txt WARNINGS REGEX "^-")

function(use_warnings target)
  target_compile_options(${target} PRIVATE ${WARNINGS})
  foreach(library ${ARGN})
    target_include_directories(
      ${target} SYSTEM PRIVATE $<TARGET_PROPERTY:${library},INTERFACE_INCLUDE_DIRECTORIES>)
  endforeach()
endfunction()

function(add_process name)
  add_executable(${name} ${ARGN})
  target_include_directories(${name} PRIVATE ${SANDBOX}/monitor/include ${SANDBOX}/tools/include
                                             ${CMAKE_CURRENT_SOURCE_DIR}/include)
  target_link_libraries(${name} ${PROCESS_LIBS})
  use_warnings(${name} ${PROCESS_LIBS})
endfunction()

# The scenario image (evaluation/sel4) and the agent image have the same monitor and
# loader. Only the root task's system description and the other domains differ.
option(AGENTIC_SCENARIOS "Build the image that runs evaluation scenarios" OFF)
option(AGENTIC_AGENT "Build the image in which a language model drives the agent" OFF)
set(TOOL_RUNTIME ${SANDBOX}/tools/common/main.c ${SANDBOX}/tools/common/dispatch.c)

# The networked tools share the client side of the link to the network domain.
set(NETWORKED_TOOLS llm-inference web-fetch email)
function(add_networked_processes)
  foreach(tool ${NETWORKED_TOOLS})
    add_process(${tool} ${SANDBOX}/tools/${tool}/tool.c ${SANDBOX}/network/src/remote.c
                ${TOOL_RUNTIME})
  endforeach()
endfunction()

if(AGENTIC_AGENT)
  set(BOOT src/boot_agent.c)
  add_process(supervisor-task ${SANDBOX}/supervisor/src/task.c)
  add_process(agent-loop ${SANDBOX}/agent/src/task.c ${SANDBOX}/agent/src/loop.c
              ${SANDBOX}/agent/src/plan.c)
  add_networked_processes()
  add_process(network ${SANDBOX}/network/src/network.c ${SANDBOX}/network/src/frames.c)
  add_process(sanitiser ${SANDBOX}/tools/sanitiser/tool.c ${TOOL_RUNTIME})
  set(images "")
  foreach(program supervisor-task agent-loop ${NETWORKED_TOOLS} sanitiser network)
    list(APPEND images "$<TARGET_FILE:${program}>")
  endforeach()
elseif(AGENTIC_SCENARIOS)
  set(SCENARIO ${SANDBOX}/../evaluation/sel4)
  set(BOOT ${SCENARIO}/boot.c)
  add_process(driver ${SCENARIO}/driver.c)
  add_process(domain ${SCENARIO}/domain.c)
  add_process(tool ${SCENARIO}/tool.c ${TOOL_RUNTIME})
  set(images "$<TARGET_FILE:driver>;$<TARGET_FILE:domain>;$<TARGET_FILE:tool>")
  # The project's own servers, for the scenarios that name them.
  foreach(tool sanitiser file-store credential-store code-exec)
    add_process(${tool} ${SANDBOX}/tools/${tool}/tool.c ${TOOL_RUNTIME})
    list(APPEND images "$<TARGET_FILE:${tool}>")
  endforeach()
  add_networked_processes()
  foreach(tool ${NETWORKED_TOOLS})
    list(APPEND images "$<TARGET_FILE:${tool}>")
  endforeach()
else()
  set(BOOT src/boot.c)
  add_process(supervisor ${SANDBOX}/supervisor/src/main.c)
  add_process(agent ${SANDBOX}/agent/src/main.c)

  foreach(tool file-store sanitiser credential-store code-exec)
    add_process(${tool} ${SANDBOX}/tools/${tool}/tool.c ${TOOL_RUNTIME})
  endforeach()
  set(images
      "$<TARGET_FILE:supervisor>;$<TARGET_FILE:agent>;$<TARGET_FILE:file-store>;$<TARGET_FILE:sanitiser>;$<TARGET_FILE:credential-store>;$<TARGET_FILE:code-exec>"
  )
endif()

include(cpio)
MakeCPIO(archive.o "${images}")

add_executable(
  monitor archive.o ${BOOT} src/loader.c ${SANDBOX}/monitor/src/core.c ${SANDBOX}/monitor/src/serve.c
          ${SANDBOX}/monitor/src/platform_sel4.c)
target_include_directories(monitor PRIVATE ${SANDBOX}/monitor/include ${SANDBOX}/tools/include
                                           ${CMAKE_CURRENT_SOURCE_DIR}/include)
set(MONITOR_LIBS sel4 muslc utils sel4muslcsys sel4platsupport sel4utils sel4debug sel4allocman)
target_link_libraries(monitor ${MONITOR_LIBS})
use_warnings(monitor ${MONITOR_LIBS})

include(rootserver)
DeclareRootserver(monitor)

configure_file(check_texts.py ${CMAKE_BINARY_DIR}/check COPYONLY)
if(AGENTIC_PLATFORM STREQUAL "bcm2711")
  # The seL4 build system has no QEMU settings for the Raspberry Pi 4.
  configure_file(simulate_bcm2711.py ${CMAKE_BINARY_DIR}/simulate COPYONLY)
else()
  include(simulation)
  GenerateSimulateScript()
endif()
