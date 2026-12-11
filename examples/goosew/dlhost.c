/* Loads a goosew --shared library and calls kernel.goose's sum_sq by name:
 *
 *   bin/goosew kernel.goose --shared -O2 -o libkernel.so
 *   cc dlhost.c -o dlhost && ./dlhost ./libkernel.so        (-ldl on Linux)
 */
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>

typedef struct { void *data; int64_t len; } gs_slice;

int main(int argc, char **argv) {
    void *lib = dlopen(argc > 1 ? argv[1] : "./libkernel.so", RTLD_NOW);
    if (!lib) { printf("dlopen: %s\n", dlerror()); return 1; }
    void (*init)(int, char **) = (void (*)(int, char **))dlsym(lib, "goose_init");
    int64_t (*sum_sq)(gs_slice) = (int64_t (*)(gs_slice))dlsym(lib, "sum_sq");
    if (!init || !sum_sq) { printf("dlsym: goose_init %p, sum_sq %p\n", (void *)init, (void *)sum_sq); return 1; }
    int64_t xs[] = {1, 2, 3, 4};
    init(argc, argv);
    printf("sum_sq = %lld\n", (long long)sum_sq((gs_slice){xs, 4}));
    return 0;
}
