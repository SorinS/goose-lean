; goose-goose: clamp_i16(i16, i16, i16) -> i16, line 3, specialization 1
section .text
global gg_function_1
gg_function_1:
	cmp	edi, edx
	cmovle	edx, edi
	cmp	edi, esi
	cmovl	edx, esi
	mov	eax, edx
	ret
