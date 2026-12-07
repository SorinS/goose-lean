// A nested function passes its parameter beside a variable of the function
// it is nested in, which the outer function passed as that parameter.
import std;

fn inner(a: i64[>..]&, b: i64[>..]&) {
    if b.len > 3 {
        a.resize(0);
        print(b[3]);    // must trap
    }
}

fn main() {
    var v: i64[>..] = [];
    for i in 10 { v.push(i); }
    fn via(x: i64[>..]&) { inner(x, v); }
    via(v);
}
