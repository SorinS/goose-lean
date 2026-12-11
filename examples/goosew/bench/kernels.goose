// Kernels for a C host: each indexes slice parameters in a counted loop.

// The sum of squares of i64s.
export fn sum_sq(a: const i64[:]) -> i64 {
    var s: i64 = 0;
    for x in a { s += x * x; }
    return s;
}

// The same over i32s, by index.
export fn sum_sq32(a: const i32[:]) -> i32 {
    var s: i32 = 0;
    for i in 0..a.len { s += a[i] * a[i]; }
    return s;
}

// dst += k * src.
export fn axpy(dst: i32[:], k: i32, src: const i32[:]) {
    if dst.len != src.len { return; }
    for i in 0..dst.len { dst[i] += k * src[i]; }
}

// A byte transform, one byte to two: lowercase hex digits.
export fn hex_encode(dst: u8[:], src: const u8[:]) {
    if dst.len != src.len * 2 { return; }
    for i in 0..src.len {
        let b = src[i];
        let hi = b >> 4;
        let lo = b & 15;
        dst[2 * i] = hi + 48 + ((9 - (hi as i32)) >> 8 & 39) as u8;
        dst[2 * i + 1] = lo + 48 + ((9 - (lo as i32)) >> 8 & 39) as u8;
    }
}

// A byte transform, one byte to one: ASCII upper case to lower.
export fn to_lower(dst: u8[:], src: const u8[:]) {
    if dst.len != src.len { return; }
    for i in 0..src.len {
        let b = src[i];
        var d: u8 = 0;
        if b >= 65 && b <= 90 { d = 32; }
        dst[i] = b + d;
    }
}

// y = M x, with M row-major, y.len rows by x.len columns.
export fn matvec(y: i32[:], m: const i32[:], x: const i32[:]) {
    let n = y.len;
    let c = x.len;
    if m.len != n * c { return; }
    for r in 0..n {
        var s: i32 = 0;
        let row = m[r * c .. (r + 1) * c];
        for j in 0..c { s += row[j] * x[j]; }
        y[r] = s;
    }
}

// A checksum: the bytes summed into 32 bits.
export fn checksum(a: const u8[:]) -> u32 {
    var s: u32 = 0;
    for i in 0..a.len { s += a[i]; }
    return s;
}

// Adler-32, the modulus taken every 5552 bytes.
export fn adler32(a: const u8[:]) -> u32 {
    var s1: u32 = 1;
    var s2: u32 = 0;
    var at = 0;
    while at < a.len {
        var end = at + 5552;
        if end > a.len { end = a.len; }
        let part = a[at..end];
        for i in 0..part.len { s1 += part[i]; s2 += s1; }
        s1 %= 65521;
        s2 %= 65521;
        at = end;
    }
    return (s2 << 16) | s1;
}
