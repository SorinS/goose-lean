// regen.sh: --all: B2.4's eligibility rule keeps every loop in C.

// h after n rounds of h * 31 + 7: a loop whose binding the body never
// reads, which goose-goose counts down to 0.
fn hash_rounds(n: u64, h: u64) -> u64 {
    var r = h;
    for i in 0..n { r = r * 31 + 7; }
    return r;
}

fn main() {
    print(hash_rounds(3, 1));
}
