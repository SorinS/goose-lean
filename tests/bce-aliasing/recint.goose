// The same with integer references.
import std;

recursive fn rec(a: const i64[:], i: i64&, n: i64&, d: i64) {
    if d == 0 {
        rec(a, i, i, 1);
        return;
    }
    if i >= 0 && i < a.len {
        n = 1000;       // n is i
        print(a[i]);    // must trap
    }
}

fn main() {
    var a: i64[>..] = [];
    for k in 10 { a.push(k); }
    var p = 2;
    var q = 3;
    rec(a, p, q, 0);
}
