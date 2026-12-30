; goose-goose: clamp_i16(i16, i16, i16) -> i16, line 3, specialization 1
section .text
global gg_clamp_i16_1
gg_clamp_i16_1:
%line 3+0 asm/text/clamp_i16/clamp_i16.goose
	cmp	edi, edx
	cmovle	edx, edi
	cmp	edi, esi
	cmovl	edx, esi
	mov	eax, edx
	ret
