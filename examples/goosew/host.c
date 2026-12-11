/* A C host for kernel.goose's exports, as goosew writes them:
 *
 *   bin/goosew kernel.goose --target c -O2 --header kernel.h -o kernel.c
 *   bin/goosew --emit-runtime runtime.c
 *   cc -O2 host.c kernel.c runtime.c -o host -lm
 */
#include <stdio.h>
#include "kernel.h"

int main(int argc, char **argv) {
    int64_t xs[] = {1, 2, 3, 4};
    int32_t dst[] = {1, 1, 1, 1}, src[] = {1, 2, 3, 4};
    goose_init(argc, argv);
    printf("sum_sq = %lld\n", (long long)sum_sq((gs_slice){xs, 4}));
    axpy((gs_slice){dst, 4}, 10, (gs_slice){src, 4});
    printf("axpy   = %d %d %d %d\n", dst[0], dst[1], dst[2], dst[3]);
    goose_exit();
    return 0;
}
