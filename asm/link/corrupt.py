#!/usr/bin/env python3
"""corrupt.py PROGRAM CHECK [ARG...]: the byte check, tested the honest way.

PROGRAM links the proved files (bytecheck.sh has already checked it: CHECK PROGRAM ARG... passes). This script
patches copies of it, each in one place, with nothing of the check's own code: its own reading of the ELF file
(the section headers, the symbol table and the PT_LOAD segments, by Python's struct) finds the bytes, and the
line each patch must be blamed on is found in the NASM file by its text:

  - one byte of a proved function: qr_step.asm's `rol eax, 16` (c1 c0 10) rotates by 17;
  - one call pointed elsewhere: grid_cell.asm's `call gg_asm_division_by_zero` calls grid_cell_at's entry;
  - one jump inside a file: hash_rounds.asm's `jne .L6`, the back edge of its turns of eight (add rdi, -1;
    jne, 48 83 c7 ff 75), falls one byte short of its label;
  - one memory read: fnv1a.asm's `movzx r9d, byte [rdi+rdx]` (44 0f b6 0c 17) reads [rdi+rdx*2], its SIB
    byte's scale changed;
  - one memory write: xor_into.asm's `xor [rdi+r8], r9b` (46 30 0c 07) becomes `or [rdi+r8], r9b`, its
    opcode changed;
  - one bounds check: xor_into.asm's `jae .Lbounds` after `cmp r8, rcx` (49 39 c8 73) becomes `jb`, the
    panic taken where the index is in bounds;
  - one array's bound: quarter_round.asm's `cmp r8, 16` (49 83 f8 10) compares with 17, an index of 16
    let through;
  - one store into an array: quarter_round.asm's `mov [rdi+rsi*4], r9d` (44 89 0c b7) writes
    [rdi+rsi*8], its SIB byte's scale changed.

For each, CHECK COPY ARG... must exit with 1 and print a FAIL line that names that file's line. Exits with 1
if one does not.
"""
import os
import re
import struct
import subprocess
import sys
import tempfile


def read_elf(b):
    """The defined symbols by name, and the file offset of an address, through the PT_LOAD segments."""
    if b[:4] != b"\x7fELF" or b[4] != 2 or b[5] != 1:
        sys.exit("not a little-endian ELF64 file")
    phoff, shoff = struct.unpack_from("<QQ", b, 32)
    phentsize, phnum, shentsize, shnum = struct.unpack_from("<HHHH", b, 54)
    secs = [struct.unpack_from("<IIQQQQIIQQ", b, shoff + i * shentsize) for i in range(shnum)]
    loads = [p for p in (struct.unpack_from("<IIQQQQQQ", b, phoff + i * phentsize) for i in range(phnum))
             if p[0] == 1]
    symtab = [s for s in secs if s[1] == 2]
    if len(symtab) != 1:
        sys.exit("not one symbol table")
    _, _, _, _, off, size, link, _, _, _ = symtab[0]
    stroff = secs[link][4]
    syms = {}
    for k in range(1, size // 24):
        name, _, _, shndx, value, _ = struct.unpack_from("<IBBHQQ", b, off + 24 * k)
        if shndx == 0:
            continue
        n = b[stroff + name:b.index(b"\0", stroff + name)].decode()
        syms.setdefault(n, []).append(value)

    def offset(addr):
        for _, _, o, vaddr, _, filesz, _, _ in loads:
            if vaddr <= addr < vaddr + filesz:
                return o + addr - vaddr
        sys.exit(f"no PT_LOAD segment maps {addr:#x}")

    def sym(n):
        if len(syms.get(n, [])) != 1:
            sys.exit(f"not one symbol {n}")
        return syms[n][0]

    return sym, offset


def line_of(path, pattern):
    """The one line of the NASM file `path` that matches `pattern`."""
    found = [k + 1 for k, l in enumerate(open(path).read().split("\n")) if re.fullmatch(pattern, l)]
    if len(found) != 1:
        sys.exit(f"{path}: {len(found)} lines match {pattern!r}, not one")
    return found[0]


def main():
    prog, check = sys.argv[1], sys.argv[2:]
    text = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "text")
    data = open(prog, "rb").read()
    sym, offset = read_elf(data)
    cases = []

    a = sym("gg_qr_step_1")
    i = data.find(b"\xc1\xc0\x10", offset(a), offset(a) + 32)
    if i < 0:
        sys.exit("qr_step: no rol eax, 16 (c1 c0 10) in its first 32 bytes")
    cases.append(("one byte of a proved function: qr_step.asm's rol eax, 16 by 17", {i + 2: 0x11},
                  "qr_step/qr_step.asm", line_of(f"{text}/qr_step/qr_step.asm", r"\s*rol\s+eax, 16")))

    a, panic, other = sym("gg_grid_cell_1"), sym("gg_asm_division_by_zero"), sym("gg_grid_cell_at_2")
    calls = [k for k in range(64) if data[offset(a) + k] == 0xe8 and
             a + k + 5 + struct.unpack_from("<i", data, offset(a) + k + 1)[0] == panic]
    if len(calls) != 1:
        sys.exit(f"grid_cell: {len(calls)} calls of the panic routine in its first 64 bytes, not one")
    k = calls[0]
    rel = struct.pack("<i", other - (a + k + 5))
    cases.append(("one call pointed elsewhere: grid_cell.asm's call of the panic routine calls grid_cell_at's entry",
                  {offset(a) + k + 1 + j: rel[j] for j in range(4)},
                  "grid_cell/grid_cell.asm", line_of(f"{text}/grid_cell/grid_cell.asm", r"\s*call\s+gg_asm_division_by_zero")))

    a = sym("gg_hash_rounds_1")
    i = data.find(b"\x48\x83\xc7\xff\x75", offset(a), offset(a) + 96)
    if i < 0:
        sys.exit("hash_rounds: no add rdi, -1; jne (48 83 c7 ff 75) in its first 96 bytes")
    cases.append(("one jump inside a file: hash_rounds.asm's jne .L6 one byte short", {i + 5: (data[i + 5] - 1) % 256},
                  "hash_rounds/hash_rounds.asm", line_of(f"{text}/hash_rounds/hash_rounds.asm", r"\s*jne\s+\.L6")))

    a = sym("gg_fnv1a_1")
    i = data.find(b"\x44\x0f\xb6\x0c\x17", offset(a), offset(a) + 64)
    if i < 0:
        sys.exit("fnv1a: no movzx r9d, byte [rdi+rdx] (44 0f b6 0c 17) in its first 64 bytes")
    cases.append(("one memory read: fnv1a.asm's movzx r9d, byte [rdi+rdx] reads [rdi+rdx*2]", {i + 4: 0x57},
                  "fnv1a/fnv1a.asm", line_of(f"{text}/fnv1a/fnv1a.asm", r"\s*movzx\s+r9d, byte \[rdi\+rdx\]")))

    a = sym("gg_xor_into_1")
    i = data.find(b"\x46\x30\x0c\x07", offset(a), offset(a) + 64)
    if i < 0:
        sys.exit("xor_into: no xor [rdi+r8], r9b (46 30 0c 07) in its first 64 bytes")
    cases.append(("one memory write: xor_into.asm's xor [rdi+r8], r9b made or [rdi+r8], r9b", {i + 1: 0x08},
                  "xor_into/xor_into.asm", line_of(f"{text}/xor_into/xor_into.asm", r"\s*xor\s+\[rdi\+r8\], r9b")))
    i = data.find(b"\x49\x39\xc8\x73", offset(a), offset(a) + 64)
    if i < 0:
        sys.exit("xor_into: no cmp r8, rcx; jae (49 39 c8 73) in its first 64 bytes")
    cases.append(("one bounds check: xor_into.asm's jae .Lbounds made jb", {i + 3: 0x72},
                  "xor_into/xor_into.asm", line_of(f"{text}/xor_into/xor_into.asm", r"\s*jae\s+\.Lbounds")))

    a = sym("gg_quarter_round_2")
    i = data.find(b"\x49\x83\xf8\x10", offset(a), offset(a) + 64)
    if i < 0:
        sys.exit("quarter_round: no cmp r8, 16 (49 83 f8 10) in its first 64 bytes")
    cases.append(("one array's bound: quarter_round.asm's cmp r8, 16 made 17", {i + 3: 0x11},
                  "chacha20/quarter_round.asm", line_of(f"{text}/chacha20/quarter_round.asm", r"\s*cmp\s+r8, 16")))
    i = data.find(b"\x44\x89\x0c\xb7", offset(a), offset(a) + 128)
    if i < 0:
        sys.exit("quarter_round: no mov [rdi+rsi*4], r9d (44 89 0c b7) in its first 128 bytes")
    cases.append(("one store into an array: quarter_round.asm's mov [rdi+rsi*4], r9d writes [rdi+rsi*8]",
                  {i + 3: 0xf7}, "chacha20/quarter_round.asm",
                  line_of(f"{text}/chacha20/quarter_round.asm", r"\s*mov\s+\[rdi\+rsi\*4\], r9d")))

    status = 0
    with tempfile.TemporaryDirectory() as tmp:
        for what, patch, asm, line in cases:
            copy = bytearray(data)
            for o, v in patch.items():
                copy[o] = v
            path = os.path.join(tmp, os.path.basename(prog) + ".corrupt")
            open(path, "wb").write(copy)
            r = subprocess.run([check[0], path] + check[1:], capture_output=True, text=True)
            fails = [l for l in r.stdout.split("\n") if l.startswith("FAIL ")]
            named = [l for l in fails if f"{asm}:{line}:" in l]
            if r.returncode == 1 and named:
                print(f"{what}: the check fails, at {asm}:{line}:")
                for l in fails:
                    print(f"  {l}")
            else:
                print(f"{what}: the check does not fail at {asm}:{line} (exit status {r.returncode})")
                print(r.stdout + r.stderr)
                status = 1
    sys.exit(status)


if __name__ == "__main__":
    main()
