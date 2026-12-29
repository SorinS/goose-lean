; goose-goose: qr_step(u32, u32, u32) -> u32, line 2, specialization 1
section .text
global gg_function_1
gg_function_1:
	lea	eax, [rdi+rsi]
	xor	eax, edx
	rol	eax, 16
	ret
