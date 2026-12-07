fn sum_sq(a: const i64[:]) -> i64 {
    var s: i64 = 0;
    for x in a { s += x * x; }
    return s;
}

fn main() {
    var xs: i64[>..] = [];
    for i in 0..10 { xs.push(i); }
    print(sum_sq(xs));
}
