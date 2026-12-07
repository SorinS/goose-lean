// Control: two distinct arrays, a shrunk. The pass keeps b[3]'s check:
// a shrink through one reference kills every reachable length fact.
import std;

fn inner(a: i64[>..]&, b: i64[>..]&) {
    if b.len > 3 {
        a.resize(0);
        print(b[3]);
    }
}

fn main() {
    var x: i64[>..] = [];
    var y: i64[>..] = [];
    for i in 10 { x.push(i); y.push(i); }
    inner(x, y);
}
