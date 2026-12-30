; goose-goose: absdiff_u32(u32, u32) -> u32, line 2, specialization 1
section .text
global gg_absdiff_u32_1
gg_absdiff_u32_1:
%line 2+0 asm/text/absdiff_u32/absdiff_u32.goose
	mov	edx, esi
	sub	edx, edi
	mov	eax, edi
	sub	eax, esi
	cmp	edi, esi
	cmovb	eax, edx
	ret
