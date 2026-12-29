; add3(a) = a + 3, hand-written for x86-64 System V: rax = rdi + 3
section .text
global add3
add3:
	lea	rax, [rdi+3]
	ret
