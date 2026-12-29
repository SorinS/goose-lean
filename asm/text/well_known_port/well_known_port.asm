; goose-goose: well_known_port(u16) -> bool, line 3, specialization 1
section .text
global gg_function_1
gg_function_1:
	xor	eax, eax
	cmp	edi, 1024
	setb	al
	ret
