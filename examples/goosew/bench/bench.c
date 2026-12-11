/* Times kernels.goose's exports from C: per kernel, RUNS timed runs over
   fresh pseudo-random data, the minimum and the median in ns per element,
   and a hash of every result, which must agree between compilers. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include HEADER
#ifdef UP
#define S(T, p, n) ((sl_##T){(void *)(p), (n)})
#else
#define S(T, p, n) ((gs_slice){(p), (n)})
#endif
#define N 4096
#define ROWS 64
#define RUNS 9
static uint64_t rng;
static uint64_t next(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }
static void fill(void *p, size_t n) { unsigned char *b = p; for (size_t i = 0; i < n; i++) b[i] = (unsigned char)(next() >> 24); }
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
static uint64_t hash;
static void mix(const void *p, size_t n) { const unsigned char *b = p; for (size_t i = 0; i < n; i++) hash = (hash ^ b[i]) * 1099511628211ull; }
static int cmp(const void *a, const void *b) { double x = *(const double *)a, y = *(const double *)b; return (x > y) - (x < y); }
static int64_t a64[N]; static int32_t a32[N], b32[N], m32[ROWS * ROWS], y32[ROWS]; static uint8_t u8a[N], u8b[2 * N];
#define BENCH(name, elems, reps, prep, call, result, rsize) do { \
    double t[RUNS]; hash = 1469598103934665603ull; \
    for (int run = 0; run < RUNS; run++) { \
        rng = 0x9E3779B97F4A7C15ull + (uint64_t)run * 7919; prep; \
        double t0 = now(); for (int r = 0; r < (reps); r++) { call; } t[run] = (now() - t0) / ((double)(reps) * (elems)); \
        mix(result, rsize); } \
    qsort(t, RUNS, sizeof t[0], cmp); \
    printf("%-11s min %7.3f  median %7.3f ns/elem  hash %016llx\n", name, t[0], t[RUNS / 2], (unsigned long long)hash); } while (0)
int main(int argc, char **argv) {
    goose_init(argc, argv);
    int64_t r64 = 0; int32_t r32 = 0; uint32_t ru = 0;
    BENCH("sum_sq", N, 20000, fill(a64, sizeof a64), r64 += sum_sq(S(i64, a64, N)), &r64, sizeof r64);
    BENCH("sum_sq32", N, 20000, fill(a32, sizeof a32), r32 += sum_sq32(S(i32, a32, N)), &r32, sizeof r32);
    BENCH("axpy", N, 20000, (fill(a32, sizeof a32), fill(b32, sizeof b32)), axpy(S(i32, a32, N), 3 + r, S(i32, b32, N)), a32, sizeof a32);
    BENCH("hex_encode", N, 20000, fill(u8a, sizeof u8a), (u8a[r & (N - 1)]++, hex_encode(S(u8, u8b, 2 * N), S(u8, u8a, N))), u8b, sizeof u8b);
    BENCH("to_lower", N, 20000, fill(u8a, sizeof u8a), (u8a[r & (N - 1)]++, to_lower(S(u8, u8b, N), S(u8, u8a, N))), u8b, N);
    BENCH("matvec", ROWS * ROWS, 20000, (fill(m32, sizeof m32), fill(b32, sizeof b32)), (b32[r & (ROWS - 1)]++, matvec(S(i32, y32, ROWS), S(i32, m32, ROWS * ROWS), S(i32, b32, ROWS))), y32, sizeof y32);
    BENCH("checksum", N, 20000, fill(u8a, sizeof u8a), ru += checksum(S(u8, u8a, N)), &ru, sizeof ru);
    BENCH("adler32", N, 20000, fill(u8a, sizeof u8a), ru += adler32(S(u8, u8a, N)), &ru, sizeof ru);
    goose_exit();
    return 0;
}
