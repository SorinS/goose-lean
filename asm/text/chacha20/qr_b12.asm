; goose-goose: qr_b12(u32, u32, u32) -> u32, line 17, specialization 5
section .text
global gg_qr_b12_5
gg_qr_b12_5:
%line 17+0 asm/text/chacha20/chacha20.goose
	lea	eax, [rsi+rdx]
	xor	eax, edi
	rol	eax, 12
	ret
