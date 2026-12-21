"""Check the cube-root divisibility obstruction with exact binary digits.

Example: python check_digits.py 100000000
Install gmpy2 for large limits. Only integer arithmetic is used.
For a short independent comparison, run python check_digits.py 10000 --bits 8 --plain.
"""
import argparse
import hashlib
import platform
import sys

from check_exception import icbrt, require


def engine(plain):
    if not plain:
        try:
            import gmpy2 as g
        except ImportError:
            pass
        else:
            return g.mpz, lambda x: g.iroot(x, 3)[0], "gmpy2 " + g.version() + ", " + g.mp_version()
    return int, icbrt, "standard Python"


def digits(s, precision, integer, cube_root):
    """Little-endian bits of floor(2^precision * 2^(s/3)), with a checked floor."""
    target = integer(1) << (3*precision + s)
    root = cube_root(target)
    require(root**3 < target < (root+1)**3, "invalid cube root")
    raw = root.to_bytes(precision//8 + 1, "little")
    require(integer.from_bytes(raw, "little") == root, "byte conversion failed")
    print(f"root {s}, SHA-256 of {len(raw)} bytes: {hashlib.sha256(raw).hexdigest()}", flush=True)
    return raw


def bits(raw, shift, length, mask):
    require(shift >= 0, "missing digits")
    start = shift >> 3
    return (int.from_bytes(raw[start:start+length], "little") >> (shift & 7)) & mask


def check(limit, width=40, plain=False):
    require(limit >= 1 and 5 <= width <= 64, "expected k >= 1 and 5 <= bits <= 64")
    integer, cube_root, library = engine(plain)
    print("Python", platform.python_version(), "with", library)
    print("k from 1 through", limit, "inclusive. Bits per fractional part:", width)
    N = limit+1
    cutoff = min(N, max(10_001, 3*width-1))
    Q = 1 << width
    precision = (2*N)//3 + width
    roots = {s: digits(s, precision, integer, cube_root) for s in (1, 2)}
    length, mask, mask2 = (width+14)//8, Q-1, Q*Q-1
    cubes = N//3
    survivors = direct = windows = filtered = full = 0
    prefix = [0, 0, 0]
    forced = []
    for s in (1, 2):
        # n=k+1=3m+s. For X=2^(n/3), take the first width digits
        # after the binary point in X and in X^2.
        raw, raw2 = roots[s], roots[3-s]
        start = 1 if s == 1 else 0
        for m in range(start, (N-s)//3 + 1):
            n = 3*m+s
            shift = precision-width-m
            shift2 = precision-width-(2*m+s-1)
            E = bits(raw, shift, length, mask)
            F = bits(raw2, shift2, length, mask)
            residue = (3*(F*Q+E*E)) & mask2
            # If r | 2^n-1 and r >= Q, an integer lies in
            # [3(FQ+E^2)/Q^2 - 2/Q, 3(FQ+E^2)/Q^2 + 9/Q].
            keep = residue <= 2*Q or residue >= Q*Q-9*Q
            if n >= 3*width:
                filtered += 1
                if keep:
                    survivors += 1
                    if n <= cutoff:
                        prefix[2] += 1
                elif n > cutoff:
                    continue
            direct += 1
            power = integer(1) << n
            M = power-1
            r = cube_root(power)
            require(r**3 < power < (r+1)**3, "floor failed at k="+str(n-1))
            if n <= cutoff:
                # Independent of the two stored bit strings. For s != 0,
                # scaling either X or X^2 by Q never gives an integer.
                require(E == (cube_root(power << (3*width)) & mask), "mismatch in X")
                require(F == (cube_root(power**2 << (3*width)) & mask), "mismatch in X^2")
                prefix[0] += 1
            divides = M % r == 0
            require(not divides or n < 3*width or keep, "missed divisor")
            window = r >= 2 and r**3+r**2+r <= M and M**2 < (r*(r+1))**3
            if n <= cutoff and window:
                windows += 1
            if divides and r >= 2:
                full += 1
                if n <= cutoff:
                    prefix[1] += 1
                if window:
                    forced.append(n-1)
    small = sum(1 for n in range(2, min(N+1, 3*width)) if n % 3)
    require(cubes + filtered + small == limit, "incomplete coverage")
    require(direct == prefix[0]+survivors-prefix[2], "wrong number of exact checks")
    require(prefix[0] == cutoff-1-cutoff//3, "prefix check failed")
    print("Cube indices excluded:", cubes)
    print("Small noncube indices checked directly:", small)
    print("Noncube indices screened by the digit test:", filtered)
    print("Digit test survivors, all checked directly:", survivors)
    print("Direct checks including the comparison range:", direct)
    print(f"Comparison through k={cutoff-1}: {prefix[0]} pairs of digit blocks checked, "
          f"{windows} inside the necessary interval.")
    print("Noncube indices with floor(2^(n/3)) >= 2 dividing 2^n-1:", full)
    if forced:
        print("These k need further examination:", forced)
        return 1
    print("PASS. No exponent meets the necessary interval and divisibility conditions.")
    return 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int, nargs="?", default=10_000)
    parser.add_argument("--bits", type=int, default=40, dest="width")
    parser.add_argument("--plain", action="store_true", help="Use standard-library integer arithmetic.")
    sys.exit(check(**vars(parser.parse_args())))
