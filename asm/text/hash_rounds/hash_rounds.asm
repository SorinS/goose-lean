; goose-goose: hash_rounds(u64, u64) -> u64, line 5, specialization 1
section .text
global gg_hash_rounds_1
gg_hash_rounds_1:
%line 7+0 asm/text/hash_rounds/hash_rounds.goose
	mov	rax, rsi
	test	rdi, rdi
	je	.L3
.L1:
	mov	rdx, rax
	shl	rdx, 5
	sub	rdx, rax
	lea	rax, [rdx+7]
	add	rdi, -1
	jne	.L1
.L3:
%line 8+0 asm/text/hash_rounds/hash_rounds.goose
	ret
