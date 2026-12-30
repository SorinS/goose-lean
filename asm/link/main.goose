// The routines of the proved NASM files against Goose's own code, on random
// inputs. With the arguments `divide-by-zero grid_cell` (or `grid_cell_at`),
// the routine is called with a zero width instead, and with
// `index-out-of-bounds xor_into`, xor_into.asm with a src shorter than its
// dst; neither must return: the process ends in the C runtime's panic
// routine, as panic.sh checks.
import std;
import os;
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

// text/hash_rounds/hash_rounds.goose's function.
fn hash_rounds(n: u64, h: u64) -> u64 {
    var r = h;
    for i in 0..n { r = r * 31 + 7; }
    return r;
}

// text/grid_cell/grid_cell.goose's functions.
fn grid_cell(i: u32, width: u32) -> u32 {
    let row = i / width;
    let col = i % width;
    return (row << 16) | col;
}
fn grid_cell_at(i: u32, width: u32, origin: u32) -> u32 {
    return grid_cell(i, width) + origin;
}

// text/fnv1a/fnv1a.goose's function.
fn fnv1a(data: const u8[:]) -> u64 {
    var h: u64 = 0xcbf29ce484222325;
    for b in data { h = (h ^ b) * 0x100000001b3; }
    return h;
}

// text/xor_into/xor_into.goose's function.
fn xor_into(dst: u8[:], src: const u8[:]) {
    for i in 0..dst.len { dst[i] = dst[i] ^ src[i]; }
}

// The zero divisor's path: nothing printed first, and nothing after but a
// return that must not happen.
fn divide_by_zero(which: const u8[:]) {
    if which == "grid_cell" {
        let r = proved::grid_cell_gg_function_1(100, 0, 0);
        print("grid_cell returned ", r, " on a zero width");
    } else if which == "grid_cell_at" {
        let r = proved::grid_cell_gg_function_2(100, 0, 0x00020005, 0);
        print("grid_cell_at returned ", r, " on a zero width");
    } else {
        print("divide-by-zero: grid_cell or grid_cell_at, not ", which);
    }
    exit(2);
}

// The path of a bounds check that fails: xor_into.asm with src shorter than
// dst, called straight (not through xor_into_try), so that its panic routine
// ends the process; nothing printed first.
fn index_out_of_bounds(which: const u8[:]) {
    if which == "xor_into" {
        var dst: u8[8] = [1, 2, 3, 4, 5, 6, 7, 8];
        let src: u8[5] = [8, 7, 6, 5, 4];
        proved::xor_into_gg_function_1(dst, src, 0);
        print("xor_into returned on a src shorter than its dst");
    } else {
        print("index-out-of-bounds: xor_into, not ", which);
    }
    exit(2);
}

fn main() {
    let argv = args();
    if argv.len == 3 && argv[1] == "divide-by-zero" { divide_by_zero(argv[2]); }
    if argv.len == 3 && argv[1] == "index-out-of-bounds" { index_out_of_bounds(argv[2]); }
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
    var hbad = 0;
    var hrounds: u64 = 0;
    for i in 1000000 {
        x = x ^ (x << 13); x = x ^ (x >> 7); x = x ^ (x << 17);
        // up to 1023 rounds, and none every sixteenth time
        let n = if i % 16 == 0 { 0 } else { x & 1023 };
        let h = x >> 10;
        if proved::hash_rounds_gg_function_1(n, h, 0) != hash_rounds(n, h) { hbad++; }
        hrounds += n;
    }
    print("hash_rounds: ", proved::hash_rounds_gg_function_1(3, 1, 0), " ", proved::hash_rounds_gg_function_1(0, 5, 0),
          "; 1000000 random inputs (", hrounds, " rounds), ", hbad, " differ");
    var gbad = 0;
    var gatbad = 0;
    for i in 1000000 {
        x = x ^ (x << 13); x = x ^ (x >> 7); x = x ^ (x << 17);
        let n = x as! u32;
        // widths of every size, small ones every fourth time, never zero
        // (Goose's own / would panic)
        let w = if (i & 3) == 0 { ((x >> 32) as! u32) & 0xff } else { (x >> 32) as! u32 };
        let width = if w == 0 { 1 } else { w };
        let origin = (x >> 16) as! u32;
        if proved::grid_cell_gg_function_1(n, width, 0) != grid_cell(n, width) { gbad++; }
        if proved::grid_cell_gg_function_2(n, width, origin, 0) != grid_cell_at(n, width, origin) { gatbad++; }
    }
    print("grid_cell: ", proved::grid_cell_gg_function_1(10, 3, 0), " ", proved::grid_cell_gg_function_1(0xffffffff, 1, 0),
          "; 1000000 random inputs, ", gbad, " differ");
    print("grid_cell_at: ", proved::grid_cell_gg_function_2(10, 3, 0x00020005, 0),
          "; 1000000 random inputs, ", gatbad, " differ");
    // fnv1a: slices of a buffer of random bytes, up to 1,023 bytes long from
    // any offset, empty every sixteenth time; a few bytes of the buffer
    // change at each turn
    var buf: u8[2048] = [0; 2048];
    for j in 0..2048 {
        x = x ^ (x << 13); x = x ^ (x >> 7); x = x ^ (x << 17);
        buf[j] = (x >> 24) as! u8;
    }
    var fbad = 0;
    var fbytes: i64 = 0;
    for i in 1000000 {
        x = x ^ (x << 13); x = x ^ (x >> 7); x = x ^ (x << 17);
        buf[(x >> 40) & 2047] = (x >> 8) as! u8;
        let n = if i % 16 == 0 { 0 } else { (x & 1023) as! i64 };
        let at = ((x >> 12) & 1023) as! i64;
        let s = buf[at..at + n];
        if proved::fnv1a_gg_function_1(s, 0) != fnv1a(s) { fbad++; }
        fbytes += n;
    }
    print("fnv1a: ", proved::fnv1a_gg_function_1("hello", 0), " ", proved::fnv1a_gg_function_1("", 0),
          "; 1000000 random slices (", fbytes, " bytes), ", fbad, " differ");
    // xor_into: dst a slice of one buffer and src of another (the theorem's
    // dst overlaps no other argument), up to 1,023 bytes from any offset, dst
    // empty every sixteenth time; src as long as dst or up to 7 bytes longer,
    // but shorter every eighth time, where the file must reach its panic
    // routine (xor_into_try, in panic.c, catches it in this process) having
    // xored dst's bytes before src's end and no other, as Goose's own code
    // does before its bounds check fails. Goose's own code runs on a copy of
    // dst's buffer, on the bytes before src's end where src is shorter: the
    // two buffers must stay the same, around dst after each call and whole at
    // the end, and src's buffer must stay as it was.
    var dbuf: u8[2048] = [0; 2048];
    var rbuf: u8[2048] = [0; 2048];
    var sbuf: u8[2056] = [0; 2056];
    var cbuf: u8[2056] = [0; 2056];
    for j in 0..2048 {
        x = x ^ (x << 13); x = x ^ (x >> 7); x = x ^ (x << 17);
        dbuf[j] = (x >> 24) as! u8;
        rbuf[j] = dbuf[j];
    }
    for j in 0..2056 {
        x = x ^ (x << 13); x = x ^ (x >> 7); x = x ^ (x << 17);
        sbuf[j] = (x >> 24) as! u8;
        cbuf[j] = sbuf[j];
    }
    var demo: u8[4] = [1, 2, 3, 4];
    let key: u8[4] = [5, 6, 7, 8];
    let demo_r = proved::xor_into_try(demo, key);
    var xbad = 0;
    var xshort = 0;
    var xpanics: i64 = 0;
    var xbytes: i64 = 0;
    for i in 1000000 {
        x = x ^ (x << 13); x = x ^ (x >> 7); x = x ^ (x << 17);
        let n = if i % 16 == 0 { 0 } else { (x & 1023) as! i64 };
        let at = ((x >> 12) & 1023) as! i64;
        let sat = ((x >> 22) & 1023) as! i64;
        let short = i % 8 == 3 && n > 0;
        let m = if short { (((x >> 32) & 0xffffff) as! i64) % n } else { n + ((x >> 56) & 7) as! i64 };
        let src = sbuf[sat..sat + m];
        // the bytes Goose's own code xors before it returns, or before its
        // bounds check fails
        let k = if short { m } else { n };
        xor_into(rbuf[at..at + k], src);
        let p = proved::xor_into_try(dbuf[at..at + n], src);
        if short {
            xshort++;
            xpanics += p;
            if p != 1 { xbad++; }
        } else if p != 0 {
            xbad++;
        }
        let lo = if at < 16 { 0 } else { at - 16 };
        let hi = if at + n + 16 > 2048 { 2048 } else { at + n + 16 };
        for j in lo..hi {
            if dbuf[j] != rbuf[j] { xbad++; break; }
        }
        xbytes += k;
    }
    for j in 0..2048 { if dbuf[j] != rbuf[j] { xbad++; } }
    for j in 0..2056 { if sbuf[j] != cbuf[j] { xbad++; } }
    print("xor_into: ", demo[0], " ", demo[1], " ", demo[2], " ", demo[3], " (", demo_r,
          "); 1000000 random slices (", xbytes, " bytes; ", xshort, " with src shorter, ", xpanics,
          " of them to the panic routine), ", xbad, " differ");
    if bad != 0 || qbad != 0 || wbad != 0 || cbad != 0 || abad != 0 || hbad != 0 || gbad != 0 || gatbad != 0 || fbad != 0 || xbad != 0 { exit(1); }
}
