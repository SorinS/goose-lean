; goose-goose: qr_step(u32, u32, u32) -> u32, line 2, specialization 1
section .text
global gg_function_1
gg_function_1:
%line 3+0 asm/text/qr_step/qr_step.goose
	lea	eax, [rdi+rsi]
%line 4+0 asm/text/qr_step/qr_step.goose
	xor	eax, edx
%line 5+0 asm/text/qr_step/qr_step.goose
	rol	eax, 16
	ret
