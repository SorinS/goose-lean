// The routines proved in GooseAsm/, linked from the files the proofs read.
namespace proved;
extern fn add3(a: u64) -> u64;   // GooseAsm/Add3.lean: rax = rdi + 3
// goose-goose names each function after its name and specialization (since
// B2.5, gg_qr_step_1 and so on), which are these files' symbols as goose-asm
// assembles them, and gives every function a trailing frame base, which these
// ignore.
// GooseAsm/QrStep.lean: rax = qr_step(a, b, d), hiss's translation.
extern fn gg_qr_step_1(a: u32, b: u32, d: u32, base: i64) -> u32;
// GooseAsm/WellKnownPort.lean: al = well_known_port(port).
extern fn gg_well_known_port_1(port: u16, base: i64) -> bool;
// GooseAsm/ClampI16.lean: ax = clamp_i16(x, lo, hi).
extern fn gg_clamp_i16_1(x: i16, lo: i16, hi: i16, base: i64) -> i16;
// GooseAsm/AbsdiffU32.lean: rax = absdiff_u32(a, b).
extern fn gg_absdiff_u32_1(a: u32, b: u32, base: i64) -> u32;
// GooseAsm/HashRounds.lean: rax = hash_rounds(n, h), a loop of n rounds.
extern fn gg_hash_rounds_1(n: u64, h: u64, base: i64) -> u64;
// GooseAsm/GridCell.lean: rax = grid_cell(i, width); a zero width enters the
// panic routine, panic.c's gg_asm_division_by_zero, which exits.
extern fn gg_grid_cell_1(i: u32, width: u32, base: i64) -> u32;
// GooseAsm/GridCellAt.lean: rax = grid_cell_at(i, width, origin), grid_cell
// inlined into it; a zero width enters the same panic routine.
extern fn gg_grid_cell_at_2(i: u32, width: u32, origin: u32, base: i64) -> u32;
// GooseAsm/Fnv1a.lean: rax = fnv1a(data), a loop over the slice's bytes, which
// it only reads. goose passes the slice to C as a { data, len } struct, which
// System V passes in rdi and rsi, as goose-goose's C passes its gg_slice.
extern fn gg_fnv1a_1(data: const u8[:], base: i64) -> u64;
// GooseAsm/XorInto.lean: dst[i] ^= src[i] for each byte of dst, a loop that
// writes the slice in rdi and rsi and reads the one in rdx and rcx; where src
// is shorter, it calls the panic routine, panic.c's
// gg_asm_index_out_of_bounds, which exits.
extern fn gg_xor_into_1(dst: u8[:], src: const u8[:], base: i64);
// panic.c: xor_into.asm on dst and src, 1 if it reached its panic routine
// (which then returns here instead of ending the process), 0 if it returned.
extern fn xor_into_try(dst: u8[:], src: const u8[:]) -> i64;
// GooseAsm/QuarterRound.lean: ChaCha20's quarter round on the state x at the
// indices ia, ib, ic and id, as goose-goose B2.5 ships it; goose passes the
// u32[16]& as a pointer to its 16 words, in rdi. An index out of bounds calls
// the panic routine, panic.c's gg_asm_index_out_of_bounds, which exits.
extern fn gg_quarter_round_2(x: u32[16]&, ia: i64, ib: i64, ic: i64, id: i64, base: i64);
// panic.c: quarter_round.asm on x and the indices, 1 if it reached its panic
// routine (which then returns here), 0 if it returned.
extern fn quarter_round_try(x: u32[16]&, ia: i64, ib: i64, ic: i64, id: i64) -> i64;
// GooseAsm/ChachaBlock.lean: ChaCha20's block function as goose-goose B2.5
// ships it, state and out by reference, its loop in assembly: out the ten
// double rounds' words plus the state's, the state as it was.
extern fn gg_chacha_block_1(state: u32[16]&, out: u32[16]&, base: i64);
// text/chacha20's other files, from the same MANIFEST: the byte check wants
// each of them in the program, and the linker keeps only what the program
// calls. The B1 steps chacha_block inlines, checked against Goose's own code;
// no theorem is about them.
extern fn gg_qr_step_3(a: u32, b: u32, d: u32, base: i64) -> u32;
extern fn gg_qr_b12_5(b: u32, c: u32, d: u32, base: i64) -> u32;
extern fn gg_qr_d8_6(a: u32, b: u32, d: u32, base: i64) -> u32;
extern fn gg_qr_b7_7(b: u32, c: u32, d: u32, base: i64) -> u32;
extern fn gg_add32_4(a: u32, b: u32, base: i64) -> u32;
