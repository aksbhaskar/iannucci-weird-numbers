"""Direct, exact search for equality and counterexamples through k=13.

No tables of weird numbers, numerical real roots or external modules are used.
"""
from math import isqrt


def prime(n):
    if n < 2 or (n % 2 == 0 and n != 2):
        return False
    return all(n % p for p in range(3, isqrt(n)+1, 2))


def margin(Y, a):
    # The sign is that of F(cbrt(Y))-a, by multiplication by the two
    # complex conjugate factors. Their product is strictly positive.
    P, A = Y+2, a+4*(Y+1)
    return P**3*(Y**2-Y) - A**3 - 3*P**2*Y*A


def search(k):
    Y = 1 << (k+1)
    M = Y-1
    # Retain precisely integer a >= F(t), including all equalities.
    low, high = -1, Y**2
    while high-low > 1:
        mid = (low+high)//2
        if margin(Y, mid) > 0:
            low = mid
        else:
            high = mid
    threshold = high
    tested, kept = 0, []
    for p in range(M+2, 2*M, 2):
        if not prime(p):
            continue
        x = p-M
        base = M*(p+1)
        # q <= a and a >= threshold give the two upper bounds on q.
        qmax = min(base//(x+1), (base-threshold)//x)
        if qmax <= p or x <= 2:
            continue
        # A nonzero step u has J*abs(u) <= x-2, with J >= 1.
        jmin = max(1, threshold//qmax)
        du = (x-2)//jmin
        for L in range(1, (qmax+du)//p+1):
            # Include both possible signs. Only odd q can be prime.
            start = max(p+2, L*p-du) | 1
            end = min(qmax, L*p+du)
            for q in range(start, end+1, 2):
                a = base-x*q
                J = a//q
                if q == L*p or J*abs(q-L*p) > x-2:
                    continue
                tested += 1
                if a % p <= M or (a-J*q) % p <= M:
                    continue
                if not prime(q) or any((a-i*q) % p <= M for i in range(J+1)):
                    continue
                kept.append((k, p, q, a, margin(Y, a)))
    print("k =", k, "step candidates =", tested, "at or above the bound =", len(kept))
    return kept


if __name__ == "__main__":
    results = [row for k in range(1, 14) for row in search(k)]
    print("(k, p, q, a, signed norm) =", results)
    if any(row[-1] < 0 for row in results):
        raise SystemExit("Counterexample to the proposed inequality")
    if results != [(8, 569, 4561, 26732, 0)]:
        raise SystemExit("Unexpected list of equality cases")
    print("PASS. No excess exceeds the bound for k <= 13.")
