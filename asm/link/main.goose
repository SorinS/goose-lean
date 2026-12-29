// The routines of the proved NASM files against Goose's own code, on random
// inputs.
import std;
import proved from "./proved";

fn reference(a: u64) -> u64 { return a + 3; }

// text/qr_step/qr_step.goose's function, which goose-goose compiled to qr_step.asm.
fn qr_step(a: u32, b: u32, d: u32) -> u32 {
    let s = a + b;
    let t = d ^ s;
    return (t << 16) | (t >> 16);
}

// text/well_known_port/well_known_port.goose's function.
fn well_known_port(port: u16) -> bool {
    return port < 1024;
}

// text/clamp_i16/clamp_i16.goose's function.
fn clamp_i16(x: i16, lo: i16, hi: i16) -> i16 {
    if x < lo { return lo; }
    if x > hi { return hi; }
    return x;
}

// text/absdiff_u32/absdiff_u32.goose's function.
fn absdiff_u32(a: u32, b: u32) -> u32 {
    if a < b { return b - a; }
    return a - b;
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
        if proved::qr_step_gg_function_1(a, b, d, 0) != qr_step(a, b, d) { qbad++; }
    }
    print("qr_step: ", proved::qr_step_gg_function_1(0x11111111, 0x01020304, 0x9b8d6f43, 0), "; 1000000 random inputs, ", qbad, " differ");
    var wbad = 0;
    var wknown = 0;
    for i in 1000000 {
        x = x ^ (x << 13); x = x ^ (x >> 7); x = x ^ (x << 17);
        // every other port below 2048, so that both answers come up often
        let port = if (i & 1) == 0 { (x >> 7) as! u16 } else { (x & 2047) as! u16 };
        let w = proved::well_known_port_gg_function_1(port, 0);
        if w != well_known_port(port) { wbad++; }
        if w { wknown++; }
    }
    print("well_known_port: ", proved::well_known_port_gg_function_1(1023, 0), " ", proved::well_known_port_gg_function_1(1024, 0),
          "; 1000000 random inputs (", wknown, " well known), ", wbad, " differ");
    var cbad = 0;
    for i in 1000000 {
        x = x ^ (x << 13); x = x ^ (x >> 7); x = x ^ (x << 17);
        let v = x as! i16;
        let lo = (x >> 16) as! i16;
        let hi = (x >> 32) as! i16;
        if proved::clamp_i16_gg_function_1(v, lo, hi, 0) != clamp_i16(v, lo, hi) { cbad++; }
    }
    print("clamp_i16: ", proved::clamp_i16_gg_function_1(-20000, -10000, 10000, 0), " ", proved::clamp_i16_gg_function_1(32767, -10000, 10000, 0),
          "; 1000000 random inputs, ", cbad, " differ");
    var abad = 0;
    for i in 1000000 {
        x = x ^ (x << 13); x = x ^ (x >> 7); x = x ^ (x << 17);
        let a = x as! u32;
        let b = if i % 16 == 0 { a } else { (x >> 32) as! u32 };   // equal now and then
        if proved::absdiff_u32_gg_function_1(a, b, 0) != absdiff_u32(a, b) { abad++; }
    }
    print("absdiff_u32: ", proved::absdiff_u32_gg_function_1(3, 10, 0), " ", proved::absdiff_u32_gg_function_1(0, 0xffffffff, 0),
          "; 1000000 random inputs, ", abad, " differ");
    if bad != 0 || qbad != 0 || wbad != 0 || cbad != 0 || abad != 0 { exit(1); }
}
