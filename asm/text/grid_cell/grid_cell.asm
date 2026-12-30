; goose-goose: grid_cell(u32, u32) -> u32, line 6, specialization 1
section .text
global gg_grid_cell_1
extern gg_asm_division_by_zero
gg_grid_cell_1:
%line 7+0 asm/text/grid_cell/grid_cell.goose
	test	esi, esi
	je	.Lpanic
	mov	eax, edi
	xor	edx, edx
	div	esi
%line 9+0 asm/text/grid_cell/grid_cell.goose
	shl	eax, 16
	or	eax, edx
	nop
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
	nop
	nop
	nop
	nop
	nop
.Lpanic:
	sub	rsp, 8
	call	gg_asm_division_by_zero
