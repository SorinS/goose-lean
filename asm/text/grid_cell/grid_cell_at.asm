; goose-goose: grid_cell_at(u32, u32, u32) -> u32, line 14, specialization 2
section .text
global gg_function_2
extern gg_function_1
gg_function_2:
	push	rbx
	mov	rbx, rdx
	mov	rdx, rcx
	call	gg_function_1
	add	eax, ebx
.Lret:
	pop	rbx
	ret
