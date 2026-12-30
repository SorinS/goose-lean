; goose-goose: xor_into([:]1, [:]1) -> void, line 6, specialization 1
section .text
global gg_xor_into_1
extern gg_asm_index_out_of_bounds
gg_xor_into_1:
%line 7+0 asm/text/xor_into/xor_into.goose
	xor	r8d, r8d
	test	rsi, rsi
	jle	.L3
.L1:
	cmp	r8, rcx
	jae	.Lbounds
	movzx	r9d, byte [rdx+r8]
	xor	[rdi+r8], r9b
	add	r8, 1
	cmp	r8, rsi
	jl	.L1
.L3:
	nop
%line 6+0 asm/text/xor_into/xor_into.goose
	ret
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
.Lbounds:
	sub	rsp, 8
	call	gg_asm_index_out_of_bounds
