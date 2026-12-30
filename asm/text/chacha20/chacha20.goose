// Benchmark: ChaCha20's block function (RFC 8439, section 2.3) over 200,000
// blocks of one key and nonce, built from the B1 quarter-round steps, which
// the backend takes; the quarter round, the block function and the loop stay
// in C and call them, eight calls a quarter round. main checks block 1
// against the RFC's vector and prints a checksum of the keystream. Since
// B2.3 the quarter round over the u32[16] state compiles too (--all: its
// calls, which the C inlines, keep it in C otherwise), and since B2.4 the
// block function: its local copy of the state in sixteen variables, the
// quarter rounds and their steps inlined, the ten double rounds a loop
// counted down, rbp a register and two words and the count in stack slots.
// The eligibility rule keeps it in C without --all (a loop: 4% slower than
// clang's code, 3% faster than GCC's), and with it the steps the C inlines
// into it.
// asm: qr_step qr_b12 qr_d8 qr_b7 add32 quarter_round chacha_block main

fn qr_step(a: u32, b: u32, d: u32) -> u32 { let s = a + b; let t = d ^ s; return (t << 16) | (t >> 16); }
fn qr_b12(b: u32, c: u32, d: u32) -> u32 { let t = b ^ (c + d); return (t << 12) | (t >> 20); }
fn qr_d8(a: u32, b: u32, d: u32) -> u32 { let s = a + b; let t = d ^ s; return (t << 8) | (t >> 24); }
fn qr_b7(b: u32, c: u32, d: u32) -> u32 { let t = b ^ (c + d); return (t << 7) | (t >> 25); }
fn add32(a: u32, b: u32) -> u32 { return a + b; }

fn quarter_round(x: u32[16]&, ia: i64, ib: i64, ic: i64, id: i64) {
    let a = x[ia]; let b = x[ib]; let c = x[ic]; let d = x[id];
    let d1 = qr_step(a, b, d); let a1 = add32(a, b);
    let b1 = qr_b12(b, c, d1); let c1 = add32(c, d1);
    let d2 = qr_d8(a1, b1, d1); let a2 = add32(a1, b1);
    let b2 = qr_b7(b1, c1, d2); let c2 = add32(c1, d2);
    x[ia] = a2; x[ib] = b2; x[ic] = c2; x[id] = d2;
}

// The block's 16 words of keystream, added into out.
fn chacha_block(state: u32[16]&, out: u32[16]&) {
    var x = state;
    for round in 0..10 {
        quarter_round(x, 0, 4, 8, 12); quarter_round(x, 1, 5, 9, 13);
        quarter_round(x, 2, 6, 10, 14); quarter_round(x, 3, 7, 11, 15);
        quarter_round(x, 0, 5, 10, 15); quarter_round(x, 1, 6, 11, 12);
        quarter_round(x, 2, 7, 8, 13); quarter_round(x, 3, 4, 9, 14);
    }
    for i in 0..16 { out[i] = add32(x[i], state[i]); }
}

fn main() {
    // Section 2.3.2: key 00..1f, nonce 000000090000004a00000000.
    var state: u32[16] = [0x61707865, 0x3320646e, 0x79622d32, 0x6b206574, 0x03020100, 0x07060504, 0x0b0a0908, 0x0f0e0d0c, 0x13121110, 0x17161514, 0x1b1a1918, 0x1f1e1d1c, 0x00000001, 0x09000000, 0x4a000000, 0x00000000];
    var out: u32[16] = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    chacha_block(state, out);
    let expected: u32[16] = [0xe4e7f110, 0x15593bd1, 0x1fdd0f50, 0xc47120a3, 0xc7f4d1c7, 0x0368c033, 0x9aaa2204, 0x4e6cd4c3, 0x466482d2, 0x09aa9f07, 0x05d7c214, 0xa2028bd9, 0xd19c12b5, 0xb94e16de, 0xe883d0cb, 0x4e3c50a2];
    var matches = 0;
    for i in 0..16 { if out[i] == expected[i] { matches++; } }
    print("2.3.2 matches ", matches, " of 16");
    var sum: u32 = 0;
    for n in 0..200000 {
        state[12] = n as! u32;
        chacha_block(state, out);
        for i in 0..16 { sum = (sum ^ out[i]) * 3 + (i as! u32); }
    }
    print("checksum ", sum);
}
