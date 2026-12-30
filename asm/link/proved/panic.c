/* The C runtime's routines for a zero divisor and for an index out of bounds,
   as goose-goose's C defines them beside its runtime (24fd64d:
   gg_asm_division_by_zero and gg_asm_index_out_of_bounds in
   src/emitter.goose, gg_fail in src/runtime.goose), under their own names,
   which the proved files call. The proofs stop at their entries
   (GooseAsm/GridCell.lean's, GooseAsm/XorInto.lean's and
   GooseAsm/QuarterRound.lean's ends); the link test checks what they do
   there: the C's message on stderr, exit status 1. */
#include <setjmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static void gg_fail(const char *message) {
    fprintf(stderr, "goose runtime error: %s\n", message); exit(1);
}

void gg_asm_division_by_zero(void) { gg_fail("division by zero"); }

/* A slice as goose passes one to C, the struct { data, len }, which System V
   passes in two registers, as goose-goose's C passes its gg_slice. */
struct slice { uint8_t *data; int64_t len; };

void gg_xor_into_1(struct slice dst, struct slice src, int64_t base);

/* A reference to a u32[16], as goose passes one to C: a pointer to its 16
   words. */
void gg_quarter_round_2(uint32_t *x, int64_t ia, int64_t ib, int64_t ic, int64_t id, int64_t base);

/* Set only while xor_into_try or quarter_round_try below runs a file: then
   the routine returns to it by a long jump instead of ending the process, so
   that main.goose sees the file reach its panic routine, on a src shorter
   than dst or an index out of bounds, a million times in one process.
   Otherwise it is goose-goose's C's routine, which panic.sh checks ends the
   process as the C does. */
static jmp_buf *index_catch;

void gg_asm_index_out_of_bounds(void) {
    if (index_catch) longjmp(*index_catch, 1);
    gg_fail("array index out of bounds");
}

/* xor_into.asm on dst and src: 0 if it returned, 1 if it reached its panic
   routine. */
int64_t xor_into_try(struct slice dst, struct slice src) {
    jmp_buf here;
    if (setjmp(here)) { index_catch = NULL; return 1; }
    index_catch = &here;
    gg_xor_into_1(dst, src, 0);
    index_catch = NULL;
    return 0;
}

/* quarter_round.asm on x and the four indices: 0 if it returned, 1 if it
   reached its panic routine. */
int64_t quarter_round_try(uint32_t *x, int64_t ia, int64_t ib, int64_t ic, int64_t id) {
    jmp_buf here;
    if (setjmp(here)) { index_catch = NULL; return 1; }
    index_catch = &here;
    gg_quarter_round_2(x, ia, ib, ic, id, 0);
    index_catch = NULL;
    return 0;
}
