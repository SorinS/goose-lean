; goose-goose: hash_rounds(u64, u64) -> u64, line 5, specialization 1
section .text
global gg_hash_rounds_1
gg_hash_rounds_1:
%line 7+0 asm/text/hash_rounds/hash_rounds.goose
	mov	rax, rsi
	mov	r8, 199007908736
	mov	r9, 852891037441
	test	rdi, rdi
	je	.L1
	mov	rdx, rdi
	and	rdx, 7
	shr	rdi, 3
	test	rdx, rdx
	je	.L3
.L4:
	mov	rsi, rax
	shl	rsi, 5
	sub	rsi, rax
	lea	rax, [rsi+7]
	add	rdx, -1
	jne	.L4
.L3:
	test	rdi, rdi
	je	.L1
.L6:
	imul	rax, r9
	add	rax, r8
	add	rdi, -1
	jne	.L6
.L1:
%line 8+0 asm/text/hash_rounds/hash_rounds.goose
	ret
