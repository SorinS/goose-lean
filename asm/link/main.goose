// add3 from the proved assembly against Goose's own a + 3, on random inputs.
import std;
import proved from "./proved";

fn reference(a: u64) -> u64 { return a + 3; }

fn main() {
    var x: u64 = 0x9E3779B97F4A7C15;
    var bad = 0;
    for i in 1000000 {
        x = x ^ (x << 13); x = x ^ (x >> 7); x = x ^ (x << 17);   // xorshift64
        let a = x >> 2;                                             // no overflow in the reference
        if proved::add3(a) != reference(a) { bad++; }
    }
    print("add3: ", proved::add3(39), "; 1000000 random inputs, ", bad, " differ");
    if bad != 0 { exit(1); }
}
