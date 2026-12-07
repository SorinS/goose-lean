// The sum of squares below n, for a Wasm host: exports take and return
// numbers and bools only.
export fn sum_sq_below(n: i64) -> i64 {
    var s: i64 = 0;
    for i in 0..n { s += i * i; }
    return s;
}
