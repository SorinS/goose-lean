	.text
# goose-goose: qr_step(u32, u32, u32) -> u32, line 2, specialization 1
	.globl	gg_function_1
	.type	gg_function_1, @function
gg_function_1:
	movl	%edi, %edi
	movl	%esi, %esi
	movl	%edx, %edx
	addl	%esi, %edi
	xorl	%edi, %edx
	movq	%rdx, %rax
	shll	$16, %eax
	shrl	$16, %edx
	orl	%edx, %eax
	retq
	.size	gg_function_1, .-gg_function_1
