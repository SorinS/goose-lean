// One step of ChaCha20's quarter round (RFC 8439 §2.1): a += b; d ^= a; d <<<= 16.
fn qr_step(a: u32, b: u32, d: u32) -> u32 {
    let s = a + b;
    let t = d ^ s;
    return (t << 16) | (t >> 16);
}

fn main() {
    print(qr_step(0x11111111, 0x01020304, 0x9b8d6f43));
}
