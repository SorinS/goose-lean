// regen.sh: --all: B2.4's eligibility rule keeps every loop in C.

// One byte slice xored into another, as ChaCha20 xors its keystream into the
// message: a store through dst per byte, a read of src, and src[i]'s bounds
// check, which panics where src is shorter than dst.
fn xor_into(dst: u8[:], src: const u8[:]) {
    for i in 0..dst.len { dst[i] = dst[i] ^ src[i]; }
}

fn main() {
    var msg: u8[4] = [1, 2, 3, 4];
    let key: u8[4] = [5, 6, 7, 8];
    xor_into(msg, key);
    print(msg[0], " ", msg[1], " ", msg[2], " ", msg[3]);
}
