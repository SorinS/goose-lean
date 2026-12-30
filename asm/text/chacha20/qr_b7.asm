; goose-goose: qr_b7(u32, u32, u32) -> u32, line 19, specialization 7
section .text
global gg_qr_b7_7
gg_qr_b7_7:
%line 19+0 asm/text/chacha20/chacha20.goose
	lea	eax, [rsi+rdx]
	xor	eax, edi
	rol	eax, 7
	ret
