// i64 overflow: wraps in a release build, stops with --debug.
fn main() {
    var x: i64 = 9223372036854775807;
    x += 1;
    print(x);
}
