// A recursive back edge: rec is specialized for two distinct arrays, and its
// own call rec(a, a, 1) reuses that body with both naming one array.
import std;

recursive fn rec(a: i64[>..]&, b: i64[>..]&, d: i64) {
    if d == 0 {
        rec(a, a, 1);
        return;
    }
    if b.len > 3 {
        a.resize(0);
        print(b[3]);    // b is a, now empty: must trap
    }
}

fn main() {
    var x: i64[>..] = [];
    var y: i64[>..] = [];
    for i in 10 { x.push(i); y.push(i); }
    rec(x, y, 0);
}
