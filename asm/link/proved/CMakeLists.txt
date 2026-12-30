# The package proved's native part: the proved NASM files themselves, not
# copies (text/add3.asm and the files of each text/<name>/ of goose-goose's,
# as their MANIFESTs pin them), assembled as ELF objects by nasm, or by the
# assembler that the environment variable ASM_NASM names when the package is
# first configured (goose-asm, say); and panic.c, the C runtime's routines the
# division's files call on a zero divisor and xor_into.asm on an index out of
# bounds. x86-64 Linux only.
cmake_minimum_required(VERSION 3.20)
if(NOT (CMAKE_SYSTEM_NAME STREQUAL "Linux" AND CMAKE_SYSTEM_PROCESSOR MATCHES "^(x86_64|AMD64)$"))
    message(FATAL_ERROR "the proved files are x86-64 System V code: link them on x86-64 Linux")
endif()
enable_language(C ASM_NASM)
set(files ../../text/add3.asm)
foreach(name qr_step well_known_port clamp_i16 absdiff_u32 hash_rounds fnv1a xor_into)
    set(file ../../text/${name}/${name}.asm)
    list(APPEND files ${file})
    # goose-goose names each function it emits by its specialization, and
    # each of these files holds the first, gg_function_1: --prefix names the
    # symbol after the file (clamp_i16_gg_function_1) in the object's symbol
    # table, so the file's code is assembled as it is. nasm and goose-asm
    # both take it. It names the functions a file calls outside it too:
    # xor_into.asm's panic routine is xor_into_gg_asm_index_out_of_bounds
    # (panic.c).
    set_source_files_properties(${file} PROPERTIES COMPILE_OPTIONS "--prefix;${name}_")
endforeach()
# text/grid_cell holds two files of one source, grid_cell.asm's
# gg_function_1 and grid_cell_at.asm's gg_function_2 (into which goose-goose
# inlined grid_cell): both take the prefix grid_cell_, which nasm gives to
# the extern names too, so each zero divisor's call reaches
# grid_cell_gg_asm_division_by_zero (panic.c).
foreach(file grid_cell grid_cell_at)
    set(file ../../text/grid_cell/${file}.asm)
    list(APPEND files ${file})
    set_source_files_properties(${file} PROPERTIES COMPILE_OPTIONS "--prefix;grid_cell_")
endforeach()
add_library(proved STATIC ${files} panic.c)
# A file's call of a function outside it, nasm's `call f` (grid_cell.asm's of
# the panic routine, grid_cell_at.asm's of grid_cell), is an R_X86_64_PC32
# relocation: an executable takes it, as goose build and goose-goose link
# them, but a shared object refuses it against a symbol that another object
# could take over. goose run's JIT library is a shared object: there the calls
# are bound to the library's own definitions (-Bsymbolic).
target_link_options(proved INTERFACE
    "$<$<STREQUAL:$<TARGET_PROPERTY:TYPE>,SHARED_LIBRARY>:LINKER:-Bsymbolic>")
# nasm's objects carry no .note.GNU-stack, without which the linker makes the
# stack executable, and a proved file takes no section but .text and
# .rodata: nasm reads this line before each file, and the file's code is
# assembled as it is. (The C compiler gives panic.c's object the note.)
target_compile_options(proved PRIVATE
    "$<$<COMPILE_LANGUAGE:ASM_NASM>:--before>"
    "$<$<COMPILE_LANGUAGE:ASM_NASM>:section .note.GNU-stack noalloc noexec nowrite progbits>")
