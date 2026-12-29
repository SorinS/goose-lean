// add3 and qr_step from the proved NASM files against Goose's own code, on
// random inputs.
import std;
import proved from "./proved";

fn reference(a: u64) -> u64 { return a + 3; }

// text/qr_step/qr_step.goose's function, which goose-goose compiled to qr_step.asm.
fn qr_step(a: u32, b: u32, d: u32) -> u32 {
    let s = a + b;
    let t = d ^ s;
    return (t << 16) | (t >> 16);
}

fn main() {
    var x: u64 = 0x9E3779B97F4A7C15;
    var bad = 0;
    for i in 1000000 {
        x = x ^ (x << 13); x = x ^ (x >> 7); x = x ^ (x << 17);   // xorshift64
        let a = x >> 2;                                             // no overflow in the reference
        if proved::add3(a) != reference(a) { bad++; }
    }
    print("add3: ", proved::add3(39), "; 1000000 random inputs, ", bad, " differ");
    var qbad = 0;
    for i in 1000000 {
        x = x ^ (x << 13); x = x ^ (x >> 7); x = x ^ (x << 17);
        let a = x as! u32;
        let b = (x >> 32) as! u32;
        let d = (x >> 16) as! u32 ^ i as! u32;
        if proved::gg_function_1(a, b, d, 0) != qr_step(a, b, d) { qbad++; }
    }
    print("qr_step: ", proved::gg_function_1(0x11111111, 0x01020304, 0x9b8d6f43, 0), "; 1000000 random inputs, ", qbad, " differ");
    if bad != 0 || qbad != 0 { exit(1); }
}
