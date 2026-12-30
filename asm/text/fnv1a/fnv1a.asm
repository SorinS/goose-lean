; goose-goose: fnv1a([:]1) -> u64, line 5, specialization 1
section .text
global gg_fnv1a_1
gg_fnv1a_1:
%line 7+0 asm/text/fnv1a/fnv1a.goose
	mov	rax, -3750763034362895579
	xor	edx, edx
	test	rsi, rsi
	jle	.L3
.L1:
	mov	r8, 1099511628211
	movzx	r9d, byte [rdi+rdx]
	xor	rax, r9
	imul	rax, r8
	add	rdx, 1
	cmp	rdx, rsi
	jl	.L1
.L3:
%line 8+0 asm/text/fnv1a/fnv1a.goose
	ret
