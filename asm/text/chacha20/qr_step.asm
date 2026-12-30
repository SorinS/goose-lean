; goose-goose: qr_step(u32, u32, u32) -> u32, line 16, specialization 3
section .text
global gg_qr_step_3
gg_qr_step_3:
%line 16+0 asm/text/chacha20/chacha20.goose
	lea	eax, [rdi+rsi]
	xor	eax, edx
	rol	eax, 16
	ret
