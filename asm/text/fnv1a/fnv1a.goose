// regen.sh: --all: B2.4's eligibility rule keeps every loop in C.

// FNV-1a over a byte slice: each byte xored into the hash, which is then
// multiplied by the FNV prime; a loop over memory that reads each byte once.
fn fnv1a(data: const u8[:]) -> u64 {
    var h: u64 = 0xcbf29ce484222325;
    for b in data { h = (h ^ b) * 0x100000001b3; }
    return h;
}

fn main() {
    print(fnv1a("hello"));
}
