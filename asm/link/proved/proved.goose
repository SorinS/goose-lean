// The routines proved in GooseAsm/, linked from the files the proofs read.
namespace proved;
extern fn add3(a: u64) -> u64;   // GooseAsm/Add3.lean: rax = rdi + 3
// goose-goose names each function by its specialization, gg_function_1 in each
// of these files, which CMakeLists.txt prefixes with the file's name, and gives
// every function a trailing frame base, which these ignore.
// GooseAsm/QrStep.lean: rax = qr_step(a, b, d), hiss's translation.
extern fn qr_step_gg_function_1(a: u32, b: u32, d: u32, base: i64) -> u32;
// GooseAsm/WellKnownPort.lean: al = well_known_port(port).
extern fn well_known_port_gg_function_1(port: u16, base: i64) -> bool;
// GooseAsm/ClampI16.lean: ax = clamp_i16(x, lo, hi).
extern fn clamp_i16_gg_function_1(x: i16, lo: i16, hi: i16, base: i64) -> i16;
// GooseAsm/AbsdiffU32.lean: rax = absdiff_u32(a, b).
extern fn absdiff_u32_gg_function_1(a: u32, b: u32, base: i64) -> u32;
// GooseAsm/HashRounds.lean: rax = hash_rounds(n, h), a loop of n rounds.
extern fn hash_rounds_gg_function_1(n: u64, h: u64, base: i64) -> u64;
// GooseAsm/GridCell.lean: rax = grid_cell(i, width); a zero width enters the
// panic routine, panic.c's grid_cell_gg_asm_division_by_zero, which exits.
extern fn grid_cell_gg_function_1(i: u32, width: u32, base: i64) -> u32;
// GooseAsm/GridCellAt.lean: rax = grid_cell_at(i, width, origin), grid_cell
// inlined into it; a zero width enters the same panic routine.
extern fn grid_cell_gg_function_2(i: u32, width: u32, origin: u32, base: i64) -> u32;
// GooseAsm/Fnv1a.lean: rax = fnv1a(data), a loop over the slice's bytes, which
// it only reads. goose passes the slice to C as a { data, len } struct, which
// System V passes in rdi and rsi, as goose-goose's C passes its gg_slice.
extern fn fnv1a_gg_function_1(data: const u8[:], base: i64) -> u64;
// GooseAsm/XorInto.lean: dst[i] ^= src[i] for each byte of dst, a loop that
// writes the slice in rdi and rsi and reads the one in rdx and rcx; where src
// is shorter, it calls the panic routine, panic.c's
// xor_into_gg_asm_index_out_of_bounds, which exits.
extern fn xor_into_gg_function_1(dst: u8[:], src: const u8[:], base: i64);
// panic.c: xor_into.asm on dst and src, 1 if it reached its panic routine
// (which then returns here instead of ending the process), 0 if it returned.
extern fn xor_into_try(dst: u8[:], src: const u8[:]) -> i64;
