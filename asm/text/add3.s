	.text
	.globl	add3
	.type	add3, @function
add3:
	leaq	3(%rdi), %rax
	retq
	.size	add3, .-add3
