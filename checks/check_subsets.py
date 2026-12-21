"""Independent check using subsets of the actual proper divisors.

Run python check_subsets.py. Python 3.10+, standard library only.
"""
from bisect import bisect_right
from math import isqrt


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def primes_upto(n):
    sieve = bytearray(b"\1") * (n + 1)
    sieve[:2] = b"\0\0"
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((n - p*p)//p + 1)
    return [i for i, bit in enumerate(sieve) if bit]


def trial_prime(p):
    return p > 1 and all(p % d for d in range(2, isqrt(p) + 1))


def weird_excess(k, p, q):
    """Return zero when not weird. Test subsets by bit operations."""
    n = (1 << k)*p*q
    proper = sorted((1 << i)*f for i in range(k+1) for f in (1, p, q, p*q))[:-1]
    a = sum(proper) - n
    if a <= 0:
        return 0
    # A subset sums to n exactly when its complement sums to a.
    # Bit i records reachability of i using the divisors processed so far.
    mask = (1 << (a+1)) - 1
    reached = 1
    for d in proper:
        if d > a:
            break
        reached |= (reached << d) & mask
        if reached >> a:
            return 0
    return a


def lower_bound(k):
    """Return a rational lower bound for F(2^((k+1)/3)) with its denominator."""
    y = 1 << (k+1)
    scale = 1 << 48
    lo, hi = scale, y*scale
    while hi - lo > 1:
        mid = (lo + hi)//2
        if mid**3 <= y*scale**3:
            lo = mid
        else:
            hi = mid
    require(lo**3 <= y*scale**3 < hi**3, "bad dyadic bracket")
    # For t^3 = y, F(t) = (y+2)(t^2-t) - 4(y+1), increasing in t >= 1.
    return (y+2)*lo*(lo-scale) - 4*(y+1)*scale**2, scale**2


def main():
    expected = [(1, 0), (1, 0), (5, 0), (3, 0), (10, 0), (23, 6), (29, 9), (53, 16)]
    found = []
    equality = []
    print("k  abundant_pairs_tested  weird_pairs  weird_with_a_at_least_q")
    for k in range(1, 9):
        M = (1 << (k+1)) - 1
        # For a weird number M < p < 2M. Positivity of the excess forces
        # q < M(p+1)/(p-M), largest when p = M+2.
        primes = primes_upto(M*(M+3)//2)
        bound, denom = lower_bound(k)
        total = weird = eligible = 0
        for i in range(bisect_right(primes, M), bisect_right(primes, 2*M)):
            p = primes[i]
            cap = (M*(p+1)-1)//(p-M)
            for q in primes[i+1:bisect_right(primes, cap)]:
                total += 1
                a = weird_excess(k, p, q)
                if not a:
                    continue
                weird += 1
                require(M < a and 3*a < (M+1)*(M+2), "Iannucci inequality")
                if a >= q:
                    eligible += 1
                    require(a**3 < p**3*M**2 and a**3 < M**5+a*M**3, "conditional bounds")
                    require(a*denom <= bound, "second-order bound")
                    if a*denom == bound:
                        require((k+1) % 3 == 0, "equality in a rounded bound")
                        equality.append((k, p, q, a))
        found.append((weird, eligible))
        print(k, total, weird, eligible)
    require(found == expected, "unexpected counts")
    require(equality == [(8, 569, 4561, 26732)], "unexpected equality")
    print("Equalities through k=8:", equality)
    p, q = 4099, 3368353
    require(trial_prime(p) and trial_prime(q), "input primes at k=11")
    a = weird_excess(11, p, q)
    require(a == 3316088 and a < q and a**3 > 8*4095**5, "counterexample at k=11")
    print("PASS. Checked all 125 weird pairs through k=8 and Example 4.1 at k=11.")


if __name__ == "__main__":
    main()
