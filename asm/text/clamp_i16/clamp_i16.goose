// Clamps a 16-bit sample x to lo..hi: lo below the range, hi above it, x
// itself within it.
fn clamp_i16(x: i16, lo: i16, hi: i16) -> i16 {
    if x < lo { return lo; }
    if x > hi { return hi; }
    return x;
}

fn main() {
    print(clamp_i16(-20000, -10000, 10000), " ", clamp_i16(123, -10000, 10000), " ", clamp_i16(32767, -10000, 10000));
}
