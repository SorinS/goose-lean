// Control: two distinct arrays, an element written through a. The bounds
// pass removes b[3]'s check here (the --bce-cert record names line 8).
import std;

fn inner(a: i64[>..]&, b: i64[>..]&) {
    if b.len > 3 {
        a[0] = 1;
        print(b[3]);
    }
}

fn main() {
    var x: i64[>..] = [];
    var y: i64[>..] = [];
    for i in 10 { x.push(i); y.push(i); }
    inner(x, y);
}
