; goose-goose: grid_cell(u32, u32) -> u32, line 6, specialization 1
section .text
global gg_function_1
extern gg_asm_division_by_zero
gg_function_1:
	test	esi, esi
	je	.Lpanic
	mov	eax, edi
	xor	edx, edx
	div	esi
	shl	eax, 16
	or	eax, edx
	ret
.Lpanic:
	sub	rsp, 8
	call	gg_asm_division_by_zero
