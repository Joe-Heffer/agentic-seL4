# Kernel experiments for issue #62. Built by run.sh; not part of the sandbox.

include(${CMAKE_CURRENT_SOURCE_DIR}/settings.cmake)

cmake_minimum_required(VERSION 3.16)
project(kernel-questions C ASM)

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

set(LIBS sel4 muslc utils sel4muslcsys sel4platsupport sel4utils sel4debug)

add_executable(probe src/probe.c)
target_compile_options(probe PRIVATE -Wall -Wextra -Werror)
target_link_libraries(probe sel4runtime ${LIBS})

include(cpio)
MakeCPIO(archive.o "$<TARGET_FILE:probe>")

add_executable(experiment archive.o src/experiment.c)
# The library headers have unused parameters.
target_compile_options(experiment PRIVATE -Wall -Wextra -Werror -Wno-unused-parameter)
target_link_libraries(experiment ${LIBS} sel4allocman)

include(rootserver)
DeclareRootserver(experiment)

configure_file(check_texts.py ${CMAKE_BINARY_DIR}/check COPYONLY)
include(simulation)
GenerateSimulateScript()
