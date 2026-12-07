/* The calling context SAW's x86 verifier needs: the C type of upstream
   goose's sum_sq_g, the function kernel.goose's export sum_sq calls. */
#include <stdint.h>
int64_t sum_sq_g(int64_t *data, int64_t len);
int64_t call(int64_t *data, int64_t len) { return sum_sq_g(data, len); }
