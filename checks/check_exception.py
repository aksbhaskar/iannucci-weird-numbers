"""Check the necessary exceptional range, independently of primality.

Usage: python check_exception.py [maximum k]
No proof assistant or third-party library is required. This is a finite
calculation, conditional on the exceptional-range theorem in the paper.
"""
import sys


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def icbrt(n):
    """Floor of the positive cube root, using exact integer Newton steps."""
    x = 1 << ((n.bit_length()+2)//3)
    while True:
        y = (2*x + n//(x*x))//3
        if y >= x:
            require(x**3 <= n < (x+1)**3, 'bad cube root')
            return x
        x = y


def check(max_k):
    # With r^3+r^2+r <= M and M^2 < (r(r+1))^3, the only candidate
    # is floor(cuberoot(M)). It must divide M = r*(p-M+r).
    total = in_window = divides = 0
    for k in range(1, max_k+1):
        M = (1 << (k+1))-1
        r = icbrt(M)
        total += 1
        if r < 2 or not r**3+r**2+r <= M or not M**2 < (r*(r+1))**3:
            continue
        in_window += 1
        if M % r == 0:
            divides += 1
            print('Needs further examination at k =', k)
    print('Exponents k from 1 through', max_k)
    print('Unique cube root checked for each exponent:', total)
    print('Inside the necessary interval:', in_window)
    print('Inside the interval with r dividing M:', divides)
    if divides:
        return 1
    print('PASS. No candidate meets all three necessary conditions.')
    return 0


if __name__ == '__main__':
    limit = int(sys.argv[1]) if len(sys.argv) == 2 else 10000
    if not (len(sys.argv) <= 2 and limit > 0):
        sys.exit('Usage: python check_exception.py [positive maximum k]')
    sys.exit(check(limit))
