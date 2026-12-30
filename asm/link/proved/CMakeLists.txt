# The package proved's native part: the proved NASM files themselves, not
# copies (text/add3.asm and every file each text/<name>/MANIFEST lists, as the
# MANIFESTs pin them), assembled as ELF objects by goose-asm, found on PATH,
# or by the assembler that the environment variable ASM_NASM names when the
# package is first configured (nasm, say); and panic.c, the C runtime's routines the
# division's files call on a zero divisor and the indexing files on an index
# out of bounds. x86-64 Linux only. text/chacha20 holds goose-goose's seven
# files of ChaCha20's benchmark (quarter_round.asm and chacha_block.asm
# proved, the steps assembled for the byte check); its qr_step.asm is
# gg_qr_step_3, not text/qr_step's gg_qr_step_1.
cmake_minimum_required(VERSION 3.20)
if(NOT (CMAKE_SYSTEM_NAME STREQUAL "Linux" AND CMAKE_SYSTEM_PROCESSOR MATCHES "^(x86_64|AMD64)$"))
    message(FATAL_ERROR "the proved files are x86-64 System V code: link them on x86-64 Linux")
endif()
# goose-asm is the assembler. CMake's NASM support would look for nasm, so
# it is given goose-asm from PATH, unless ASM_NASM or CMAKE_ASM_NASM_COMPILER
# names an assembler: nasm only that way.
if(NOT DEFINED ENV{ASM_NASM} AND NOT CMAKE_ASM_NASM_COMPILER)
    find_program(GOOSE_ASM goose-asm)
    if(NOT GOOSE_ASM)
        message(FATAL_ERROR "goose-asm not found: put it on PATH, or name an assembler in ASM_NASM")
    endif()
    set(CMAKE_ASM_NASM_COMPILER ${GOOSE_ASM})
endif()
enable_language(C ASM_NASM)
set(files ../../text/add3.asm)
# Every file of each MANIFEST, as the byte check (link/bytecheck.sh) wants each
# of them in the program. Since B2.5 goose-goose names each function it emits
# after the function and its specialization (gg_qr_step_1, gg_grid_cell_at_2),
# one symbol for each file of these sources, so each file is assembled as it
# is, its names its own: main.goose's externs are the files' symbols, and the
# names they call outside them are the C runtime's routines in panic.c.
set(text ${CMAKE_CURRENT_SOURCE_DIR}/../../text)
foreach(dir qr_step well_known_port clamp_i16 absdiff_u32 hash_rounds grid_cell fnv1a xor_into chacha20)
    file(STRINGS ${text}/${dir}/MANIFEST entries)
    set_property(DIRECTORY APPEND PROPERTY CMAKE_CONFIGURE_DEPENDS ${text}/${dir}/MANIFEST)
    foreach(entry ${entries})
        string(REGEX REPLACE "^[0-9a-f]+  " "" file "${entry}")
        list(APPEND files ../../text/${dir}/${file})
    endforeach()
endforeach()
add_library(proved STATIC ${files} panic.c)
# A file's call of a function outside it, a NASM `call f` (the panic
# routines), is an R_X86_64_PC32 relocation: an executable takes it, as goose
# build and goose-goose link them, but a shared object refuses it against a
# symbol that another object could take over. goose run's JIT library is a
# shared object: there the calls are bound to the library's own definitions
# (-Bsymbolic).
target_link_options(proved INTERFACE
    "$<$<STREQUAL:$<TARGET_PROPERTY:TYPE>,SHARED_LIBRARY>:LINKER:-Bsymbolic>")
# goose-asm's objects, like nasm's, carry no .note.GNU-stack, without which
# the linker makes the stack executable, and a proved file takes no section
# but .text and .rodata: the assembler reads this line before each file, and
# the file's code is assembled as it is. (The C compiler gives panic.c's
# object the note.)
target_compile_options(proved PRIVATE
    "$<$<COMPILE_LANGUAGE:ASM_NASM>:--before>"
    "$<$<COMPILE_LANGUAGE:ASM_NASM>:section .note.GNU-stack noalloc noexec nowrite progbits>")
