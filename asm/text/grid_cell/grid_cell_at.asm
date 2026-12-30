; goose-goose: grid_cell_at(u32, u32, u32) -> u32, line 14, specialization 2
section .text
global gg_grid_cell_at_2
extern gg_asm_division_by_zero
gg_grid_cell_at_2:
%line 14+0 asm/text/grid_cell/grid_cell.goose
	mov	r8, rdx
%line 7+0 asm/text/grid_cell/grid_cell.goose
	test	esi, esi
	je	.Lpanic
	mov	eax, edi
	xor	edx, edx
	div	esi
%line 9+0 asm/text/grid_cell/grid_cell.goose
	shl	eax, 16
	or	eax, edx
%line 15+0 asm/text/grid_cell/grid_cell.goose
	add	eax, r8d
	ret
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
.Lpanic:
	sub	rsp, 8
	call	gg_asm_division_by_zero
