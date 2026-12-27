// The routines proved in GooseAsm/, linked from the files the proofs read.
namespace proved;
extern fn add3(a: u64) -> u64;   // GooseAsm/Add3.lean: rax = rdi + 3
// GooseAsm/QrStep.lean: rax = qr_step(a, b, d), hiss's translation. goose-goose
// names it by its specialization and gives every function a trailing frame
// base, which this one ignores.
extern fn gg_function_1(a: u32, b: u32, d: u32, base: i64) -> u32;
