; goose-goose: qr_d8(u32, u32, u32) -> u32, line 18, specialization 6
section .text
global gg_qr_d8_6
gg_qr_d8_6:
%line 18+0 asm/text/chacha20/chacha20.goose
	lea	eax, [rdi+rsi]
	xor	eax, edx
	rol	eax, 8
	ret
