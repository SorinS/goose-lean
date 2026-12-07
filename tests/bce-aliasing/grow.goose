// Resizable arrays: inner's a and b are distinct root classes at the call
// in outer, but outer(g) makes both name the global g.
import std;

var g: i64[>..] = [];

fn inner(a: i64[>..]&, b: i64[>..]&) {
    if b.len > 3 {
        a.resize(0);
        print(b[3]);    // b is g, now empty: must trap
    }
}

fn outer(x: i64[>..]&) { inner(x, g); }

fn main() {
    for i in 10 { g.push(i); }
    outer(g);
}
