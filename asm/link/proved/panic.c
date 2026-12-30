/* The C runtime's routines for a zero divisor and for an index out of bounds,
   as goose-goose's C defines them beside its runtime (3d553ef:
   gg_asm_division_by_zero and gg_asm_index_out_of_bounds in
   src/emitter.goose, gg_fail in src/runtime.goose), under the names that
   nasm's --prefix gives the references to them in text/grid_cell's files and
   in text/xor_into's. The proofs stop at their entries (GooseAsm/GridCell.lean's
   and GooseAsm/XorInto.lean's ends); the link test checks what they do there:
   the C's message on stderr, exit status 1. */
#include <setjmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static void gg_fail(const char *message) {
    fprintf(stderr, "goose runtime error: %s\n", message); exit(1);
}

void grid_cell_gg_asm_division_by_zero(void) { gg_fail("division by zero"); }

/* A slice as goose passes one to C, the struct { data, len }, which System V
   passes in two registers, as goose-goose's C passes its gg_slice. */
struct slice { uint8_t *data; int64_t len; };

void xor_into_gg_function_1(struct slice dst, struct slice src, int64_t base);

/* Set only while xor_into_try below runs the file: then the routine returns
   to it by a long jump instead of ending the process, so that main.goose sees
   the file reach its panic routine, on a src shorter than dst, a million times
   in one process. Otherwise it is goose-goose's C's routine, which panic.sh
   checks ends the process as the C does. */
static jmp_buf *xor_into_catch;

void xor_into_gg_asm_index_out_of_bounds(void) {
    if (xor_into_catch) longjmp(*xor_into_catch, 1);
    gg_fail("array index out of bounds");
}

/* xor_into.asm on dst and src: 0 if it returned, 1 if it reached its panic
   routine. */
int64_t xor_into_try(struct slice dst, struct slice src) {
    jmp_buf here;
    if (setjmp(here)) { xor_into_catch = NULL; return 1; }
    xor_into_catch = &here;
    xor_into_gg_function_1(dst, src, 0);
    xor_into_catch = NULL;
    return 0;
}
