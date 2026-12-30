; goose-goose: quarter_round(&64, i64, i64, i64, i64) -> void, line 22, specialization 2
section .text
global gg_quarter_round_2
extern gg_asm_index_out_of_bounds
gg_quarter_round_2:
%line 23+0 asm/text/chacha20/chacha20.goose
	cmp	rsi, 16
	jae	.Lbounds
	cmp	rdx, 16
	jae	.Lbounds
	cmp	rcx, 16
	jae	.Lbounds
	cmp	r8, 16
	jae	.Lbounds
	mov	r9d, [rdi+rsi*4]
	mov	r10d, [rdi+rdx*4]
	mov	r11d, [rdi+rcx*4]
	mov	eax, [rdi+r8*4]
%line 16+0 asm/text/chacha20/chacha20.goose
	add	r9d, r10d
	xor	eax, r9d
	rol	eax, 16
%line 17+0 asm/text/chacha20/chacha20.goose
	add	r11d, eax
	xor	r10d, r11d
	rol	r10d, 12
%line 18+0 asm/text/chacha20/chacha20.goose
	add	r9d, r10d
	xor	eax, r9d
	rol	eax, 8
%line 19+0 asm/text/chacha20/chacha20.goose
	add	r11d, eax
	xor	r10d, r11d
	rol	r10d, 7
%line 28+0 asm/text/chacha20/chacha20.goose
	mov	[rdi+rsi*4], r9d
	mov	[rdi+rdx*4], r10d
	mov	[rdi+rcx*4], r11d
	mov	[rdi+r8*4], eax
%line 22+0 asm/text/chacha20/chacha20.goose
	ret
	nop
.Lbounds:
	sub	rsp, 8
	call	gg_asm_index_out_of_bounds
