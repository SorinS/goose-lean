/* The C runtime's routine for a zero divisor, as goose-goose's C defines it
   beside its runtime (b2-calls dce818b: gg_asm_division_by_zero in
   src/emitter.goose, gg_fail in src/runtime.goose), under the name that nasm's
   --prefix gives the reference to it in text/grid_cell's files. The proofs stop
   at its entry (GooseAsm/GridCell.lean's ends); the link test checks what it
   does there: the C's message on stderr, exit status 1. */
#include <stdio.h>
#include <stdlib.h>

static void gg_fail(const char *message) {
    fprintf(stderr, "goose runtime error: %s\n", message); exit(1);
}

void grid_cell_gg_asm_division_by_zero(void) { gg_fail("division by zero"); }
