// The distance between two u32 counters, |a - b|, without wrapping.
fn absdiff_u32(a: u32, b: u32) -> u32 {
    if a < b { return b - a; }
    return a - b;
}

fn main() {
    print(absdiff_u32(3, 10), " ", absdiff_u32(10, 3), " ", absdiff_u32(0, 0xffffffff));
}
