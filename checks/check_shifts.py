"""Screen four possible lengths and six shifts for the second-order bound.

Run: python check_shifts.py 100000000
Requires gmpy2 and numpy. The power exponent is n = k+1.
"""
import hashlib
import platform
import sys
import gmpy2 as g
import numpy as np

Q = 1 << 40
MASK = np.uint64(Q-1)
OFFSETS = (-1, 0, 1, 2)


def require(ok, text):
    if not ok:
        raise ArithmeticError(text)


def expansion(s, size):
    a = g.mpz(1) << (3*size+s)
    x = g.iroot(a, 3)[0]
    require(x**3 < a < (x+1)**3, "uncertified digits")
    data = x.to_bytes((size+1)//8, "big")
    require(g.mpz.from_bytes(data, "big") == x, "bad serialization")
    print(f"root {s} at {size} bits, SHA-256 (big endian):",
          hashlib.sha256(data).hexdigest(), flush=True)
    return data + bytes(8)


def block(data, start, step, size):
    arr = np.ndarray((size,), dtype=">u8", buffer=data, offset=start//8, strides=(step,))
    return (arr >> np.uint64(24-start%8)) & MASK


def high_part(E, F):
    # Compute floor(3*(F*Q+E^2)/Q) exactly. Split E into 20-bit halves.
    a, b = E >> np.uint64(20), E & np.uint64((1 << 20)-1)
    rem = 3*((a*b << np.uint64(21))+b*b)
    require(rem.dtype == np.uint64, "integer type")
    return 3*(F+a*a)+(rem >> np.uint64(40))


def exact(n, j, found):
    a = g.mpz(1) << n
    r = g.iroot(a, 3)[0]
    require(r**3 < a < (r+1)**3, "bad direct cube root")
    L = r+j
    for b in range(6):
        if (a-1+b) % L == 0:
            found.add((n, j, b))
            print("Divisibility at (n,j,b) =", (n, j, b), flush=True)


def check(limit):
    require(limit >= 10000, "use a maximum k of at least 10000")
    print("Python", platform.python_version(), "gmpy2", g.version(),
          g.mp_version(), "NumPy", np.__version__)
    print("14 <= k <=", limit, "with n=k+1 not divisible by 3")
    N = limit+1
    precision = (((2*N)//3 + 40)//8)*8+7
    roots = [None, expansion(1, precision), expansion(2, precision)]
    found = set()
    count = fallback = comparisons = 0
    for n in range(15, 123):
        if n%3:
            for j in OFFSETS:
                exact(n, j, found)
                count += 1
    print("Direct offset checks below n=123:", count, flush=True)
    for s in (1, 2):
        last = (N-s)//3
        for a in range(41, 49):
            span = (last-a)//8+1
            chunk = 1 << 18
            for i in range(0, span, chunk):
                m = a+8*i
                size = min(chunk, span-i)
                E = block(roots[s], m+1, 1, size)
                F = block(roots[3-s], 2*m+s, 2, size)
                part = high_part(E, F)
                for j in OFFSETS:
                    # Adding 16Q makes the subtraction nonnegative.
                    y = (part + np.uint64(16*Q) - np.uint64(6*max(j, 0))*E
                         + np.uint64(6*max(-j, 0))*E) & MASK
                    count += size
                    for index in np.flatnonzero((y <= 40) | (y >= Q-40)):
                        fallback += 1
                        exact(3*(m+8*int(index))+s, j, found)
                    if i == 0:
                        for index in range(min(size, 64)):
                            n = 3*(m+8*index)+s
                            first = int(g.iroot(g.mpz(1) << (n+120), 3)[0] % Q)
                            second = int(g.iroot(g.mpz(1) << (2*n+120), 3)[0] % Q)
                            target = (3*(second*Q+(first-j*Q)**2)//Q) % Q
                            require(int(y[index]) == target, "block arithmetic mismatch")
                            comparisons += 1
        print("Scanned class", s, flush=True)
    wanted = ((N-N//3)-(14-14//3))*len(OFFSETS)
    require(count == wanted, "offset count")
    print("Total (n,j) checked:", count)
    print("Comparisons with direct high parts:", comparisons)
    print("Screen survivors at n >= 123:", fallback)
    print("All candidates (n,j,b):", sorted(found))
    if limit <= 100_000_000:
        require(found == {(17, -1, 4), (28, 0, 0)}, "unexpected divisibility list")
        print("PASS. Both remaining cases are treated in lean/Survivors.lean.")
    else:
        print("Check all listed candidates against the remaining constraints.")


if __name__ == "__main__":
    check(int(sys.argv[1]) if len(sys.argv)>1 else 100_000_000)
