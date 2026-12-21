"""Second implementation of the 100-million-exponent check.

Uses integer Newton iteration, big-endian overlapping words, a 32-bit
symmetric filter and a separate exact test on every retained exponent.
Dependencies: gmpy2 and numpy. Run with python recheck_digits.py.
"""
import hashlib
import platform
import sys

import gmpy2 as g
import numpy as np


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def floor_root(a, upper):
    """Integer Newton iteration from a proved upper bound."""
    y = upper
    while True:
        nxt = (2*y + a//(y*y))//3
        if nxt >= y:
            require(y**3 <= a < (y+1)**3, "invalid Newton result")
            return y
        y = nxt


def expansion(s, precision, common):
    # Work from the most significant bit. Always round the previous
    # approximation UP before doubling the precision.
    x, m = g.mpz(1), 0
    while m < precision:
        size = min(precision, max(32, 2*m-4))
        a = g.mpz(1) << (3*size+s)
        x = floor_root(a, (x+1) << (size-m))
        m = size
    require(x.bit_length() == precision+1, "bad root length")
    reduced = x >> (precision-common)
    print(f"root {s} at {common} fractional bits, SHA-256 (little endian):",
          hashlib.sha256(reduced.to_bytes(common//8+1, "little")).hexdigest(), flush=True)
    data = x.to_bytes((precision+1)//8, "big")
    require(g.mpz.from_bytes(data, "big") == x, "serialization error")
    return data + bytes(8)


def word(data, bit, stride, length):
    # Bit zero is the integer part. The ith word starts at bit+8*stride*i.
    region = np.ndarray((length,), dtype=">u8", buffer=data, offset=bit//8,
                        strides=(stride,))
    return (region >> np.uint64(32-bit%8)) & np.uint64(0xffffffff)


def exact(n):
    a = g.mpz(1) << n
    r = floor_root(a, g.mpz(1) << ((n+2)//3))
    if r >= 2 and (a-1) % r == 0:
        w = (a-1)//r-r*r
        print("Divisibility holds for n =", n, "with bit lengths", r.bit_length(),
              "and", w.bit_length(), flush=True)
        if n < 1000:
            print("r =", r, "and w =", w)
        require(w < r or 2*r < w, f"candidate remains at n={n}")


def check(limit):
    require(limit >= 10000, "choose a limit >= 10000")
    print("Python", platform.python_version(), "gmpy2", g.version(), g.mp_version(),
          "NumPy", np.__version__)
    print("Second calculation for 1 <= k <=", limit)
    N = limit+1
    common = (2*N)//3+40
    precision = common + 7-common%8
    tables = [None] + [expansion(s, precision, common) for s in (1, 2)]
    small = set(n for n in range(2, 96) if n%3)
    for n in sorted(small):
        exact(n)
    count = len(small)+N//3
    survivors = []
    chunk = 1 << 18
    low = np.uint64(12 << 32)
    high = np.uint64((1 << 64) - (12 << 32))
    for s in (1, 2):
        # Iterate in 8 lanes, so that consecutive 32-bit blocks start
        # one byte apart in the first table and two in the second.
        last = (N-s)//3
        for lane in range(8):
            first = 32+lane
            batches = (last-first)//8 + 1
            for i in range(0, batches, chunk):
                m = first + 8*i
                length = min(batches-i, chunk)
                f = word(tables[s], m+1, 1, length)
                h = word(tables[3-s], 2*m+s, 2, length)
                require(f.dtype == h.dtype == np.uint64, "word type")
                if i == 0:
                    for j in range(min(length, 32)):
                        n = 3*(m+8*j)+s
                        for part, exponent in ((f[j], n), (h[j], 2*n)):
                            b = g.mpz(1) << (exponent+96)
                            root = floor_root(b, g.mpz(1) << ((exponent+98)//3))
                            require(int(root % (1 << 32)) == int(part), "word mismatch")
                # Unsigned arithmetic reduces modulo 2^64. Use an
                # intentionally wider interval than the one-sided test.
                z = np.uint64(3)*((h << np.uint64(32)) + f*f)
                count += length
                for j in np.flatnonzero((z <= low) | (z >= high)):
                    survivors.append(3*(m+8*int(j))+s)
        print("Finished n congruent to", s, "modulo 3.", flush=True)
    require(count == limit, "coverage failure")
    print("Screen survivors at n >= 96:", sorted(survivors))
    for n in sorted(survivors):
        exact(n)
    print("PASS. No exponent satisfies divisibility and r <= w <= 2r.")


if __name__ == "__main__":
    check(int(sys.argv[1]) if len(sys.argv) > 1 else 100_000_000)
