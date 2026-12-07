// Integer references: inner's i and n are distinct root classes at the call
// in outer, but outer(gi) makes both name the global gi.
import std;

var gi: i64 = 0;

fn inner(a: const i64[:], i: i64&, n: i64&) {
    if i >= 0 && i < a.len {
        n = 1000;       // n is gi, and so is i
        print(a[i]);    // i is now 1000: must trap
    }
}

fn outer(a: const i64[:], x: i64&) { inner(a, x, gi); }

fn main() {
    var a: i64[>..] = [];
    for k in 10 { a.push(k); }
    gi = 2;
    outer(a, gi);
}
