// Two kernels for a C host: the sum of squares of i64s, and dst += k * src
// over i32s.
export fn sum_sq(a: const i64[:]) -> i64 {
    var s: i64 = 0;
    for x in a { s += x * x; }
    return s;
}

export fn axpy(dst: i32[:], k: i32, src: const i32[:]) {
    if dst.len != src.len { return; }
    for i in 0..dst.len { dst[i] += k * src[i]; }
}
