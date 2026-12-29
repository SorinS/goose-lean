# The package proved's native part: the proved NASM files themselves, not
# copies (text/add3.asm and text/qr_step/qr_step.asm, as their MANIFESTs pin
# them), assembled as ELF objects by nasm, or by the assembler that the
# environment variable ASM_NASM names when the package is first configured
# (goose-asm, say). x86-64 Linux only.
cmake_minimum_required(VERSION 3.20)
if(NOT (CMAKE_SYSTEM_NAME STREQUAL "Linux" AND CMAKE_SYSTEM_PROCESSOR MATCHES "^(x86_64|AMD64)$"))
    message(FATAL_ERROR "the proved files are x86-64 System V code: link them on x86-64 Linux")
endif()
enable_language(ASM_NASM)
add_library(proved STATIC ../../text/add3.asm ../../text/qr_step/qr_step.asm)
# nasm's objects carry no .note.GNU-stack, without which the linker makes the
# stack executable, and a proved file takes no section but .text and
# .rodata: nasm reads this line before each file, and the file's code is
# assembled as it is.
target_compile_options(proved PRIVATE --before "section .note.GNU-stack noalloc noexec nowrite progbits")
