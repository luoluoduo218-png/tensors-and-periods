"""Symbolic checks for the scalar endomorphism order in Section 5."""

import sympy as s

x, y, u = s.symbols("x y u")
F = y**3 - x**6 + 1


def check(f):
    num = s.cancel(f).as_numer_denom()[0]
    assert s.rem(num, F, y).expand() == 0


U = y / x
B = x**3 + x**-3
check(U**3 - (x**3 - x**-3))
check(B**2 - U**6 - 4)
check((B + U**3) / 2 - x**3)
xi = U**2
dy_dx = 2 * x**5 / y**2
check((xi.diff(x) + xi.diff(y) * dy_dx) / B - 2 / y)
assert s.gcd(u**6 + 4, 6 * u**5) == 1 and s.gcd(u**3 + 4, 3 * u**2) == 1
print("Two quotient maps and pullback of the elliptic differential: PASS")
# Multiplication in Z[zeta] in the basis 1,zeta.
Z = s.Matrix([[0, -1], [1, -1]])
I = s.eye(2)
H = I + Z
assert Z**2 + Z + I == s.zeros(2)
assert H**2 == Z and H**3 == -I and I - H == -Z and (I - H).det() == 1
assert H**2 * Z**2 == I
chars = [(-j) % 3 for j in (1, 2, 2, 2)]
assert chars == [2, 1, 1, 1]
assert [k for k in s.divisors(6) if k % 3 == 0 and k // 3 > 1] == [6]
print("Deck characters, unit 1-eta, and the degree divisibility check: PASS")
# In a complex eigenbasis the two real coordinates of each complex number
# are represented over Q by the generator Z. This tests the identity over
# the rational splitting, not the integral primitivity proved in the note.
p = s.Matrix.hstack(I, s.zeros(2, 6))
P = 6 * p.T
sigma = s.diag(Z**2, Z, Z, Z)
assert s.diag(Z, Z, Z, Z) - sigma == P * (Z - Z**2) * p / 6
assert Z - Z**2 == I + 2 * Z
assert [k for k in range(6) if all(a.is_integer for a in k * (Z - Z**2) / 6)] == [0]
order_basis = (I, 6 * Z)
gram = s.Matrix(2, 2, lambda i, j: s.trace(order_basis[i] * order_basis[j]))
assert gram.det() == -108
print("Projector formula, exact denominator 6, trace discriminant -108: PASS")
