; goose-goose: qr_step(u32, u32, u32) -> u32, line 2, specialization 1
section .text
global gg_function_1
gg_function_1:
	add	edi, esi
	xor	edx, edi
	mov	eax, edx
	shl	eax, 16
	shr	edx, 16
	or	eax, edx
	ret
