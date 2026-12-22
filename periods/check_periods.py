"""Sharp genus calculation, a cyclotomic central curve, the integral
remarking argument, and rank of the implicit period construction.
"""

from itertools import combinations_with_replacement

import sympy as s


def z(y):
    for x in list(y) if isinstance(y, s.MatrixBase) else [y]:
        assert s.simplify(x) == 0, x


# Smooth projective normalization y^3=x^6-1: test the two affine charts.
x, y, u, v = s.symbols("x y u v")
G = y**3 - x**6 + 1
Ginf = v**3 - 1 + u**6
z(s.cancel(G.subs({x: 1 / u, y: v / u**2}) * u**6 - Ginf))
for F, a, b in ((G, x, y), (Ginf, u, v)):
    assert list(s.groebner([F, F.diff(a), F.diff(b)], a, b)) == [1]
genus = 1 + (-2 * 3 + 6 * 2) // 2
assert genus == 4
# Holomorphic eigenbasis. Local orders at branch points and the three infinities.
basis = [(j, i) for j in (1, 2) for i in range(5) if 2 * j - i - 2 >= 0]
assert all(2 - j >= 0 for j, i in basis)
chars = [((i + 1) % 6, (-j) % 3) for j, i in basis]
chars += [(-a % 6, -b % 3) for a, b in chars]
assert len(set(chars)) == 8
print("Genus", genus, "holomorphic and conjugate characters", chars)
# Characters also define K-linear rational projectors.
K = s.QQ.algebraic_field(s.sqrt(-3))
root = K.from_sympy((1 + s.sqrt(-3)) / 2)
for a, b in chars:
    for c, d in chars:
        total = sum(
            (
                root ** ((i * (a - c) + 2 * j * (b - d)) % 6)
                for i in range(6)
                for j in range(3)
            ),
            K.zero,
        )
        assert total == K.convert(18 if (a, b) == (c, d) else 0)
# Multiplication table of regular differentials, divided by (dx/y^2)^2.
ws = s.Matrix([y, 1, x, x**2])
pairs = list(combinations_with_replacement(range(4), 2))
mons = [x**i for i in range(5)] + [x**i * y for i in range(3)] + [y**2]
P = s.Matrix(
    [[s.Poly(ws[i] * ws[j], x, y).coeff_monomial(m) for i, j in pairs] for m in mons]
)
assert P.rank() == 9 and len(P.nullspace()) == 1
Q = s.zeros(4)
for (i, j), c in zip(pairs, P.nullspace()[0]):
    Q[i, j] = Q[j, i] = 2 * c if i == j else c
z(ws.T * Q * ws)
assert Q.rank() == 3
print("Multiplication map rank 9, unique canonical quadric rank", Q.rank())
# Algebraic identities of conormal change under lower shear.
i = s.symbols("i", integer=True)
C = s.diag(0, i, 0, 0)
I = s.eye(4)
big = s.Matrix.vstack(s.Matrix.hstack(I, s.zeros(4)), s.Matrix.hstack(C, I))
J = s.Matrix.vstack(s.Matrix.hstack(s.zeros(4), I), s.Matrix.hstack(-I, s.zeros(4)))
z(big.T * J * big - J)
# A test matrix used for the transformation law only. No claim this test
# period equals the marked period of the curve.
X0 = s.diag(2, -1, 0, 3)
X0[0, 1] = X0[1, 0] = 1
Y0 = s.diag(1, 2, 3, 4)
Z = X0 + s.I * Y0
D = I + C * Z
H = s.Matrix([[2, -1, 0, 3], [-1, 0, 1, 4], [0, 1, 0, 2], [3, 4, 2, 5]])
Dz = D.inv().T * H * D.inv()
T = D * Q * D.T
z((T * Dz).trace() - (Q * H).trace())
z(T.applyfunc(s.im).diff(i).subs(i, 0) - (C.diff(i) * Y0 * Q + Q * Y0 * C.diff(i)))
m = T.subs(i, 1)[1:, 1:]


def row(q):
    return [
        q[j, k] * (1 + (j != k)) for j, k in combinations_with_replacement(range(3), 2)
    ]


M = s.Matrix([row(m.applyfunc(s.re)), row(m.applyfunc(s.im))])
assert M.rank() == 2
print("Integral symplectic lower shear and trace-dual conormal identity checked.")
# Any 2 independent real rows can be supplemented to rank 6.
D = M
for col in s.eye(6).tolist():
    Test = D.col_join(s.Matrix([col]))
    if Test.rank() > D.rank():
        D = Test
assert D.det() != 0
print(
    "Spatial period constraints and potential variation form a rank",
    D.rank(),
    "linear system.",
)
# The full metric first jet can be prescribed via a chart second jet.
g = s.diag(-2, 1, 2, 3)
g[0, 1] = g[1, 0] = 1
G = g.inv()
dg = [s.zeros(4) for _ in range(4)]
for h, pair in enumerate(combinations_with_replacement(range(1, 4), 2)):
    j, k = pair
    for a in range(4):
        dg[a][j, k] = dg[a][k, j] = D[a + 2, h] / (1 + (j != k))
T = [
    s.Matrix(
        4,
        4,
        lambda i, j, a=a: sum(
            G[a, k] * (dg[i][j, k] + dg[j][i, k] - dg[k][i, j]) / 2 for k in range(4)
        ),
    )
    for a in range(4)
]
for a in range(4):
    assert T[a] == T[a].T
    for i in range(4):
        for j in range(4):
            z(
                sum(T[l][a, i] * g[l, j] + T[l][a, j] * g[i, l] for l in range(4))
                - dg[a][i, j]
            )
print(
    "Chosen d gamma is exactly realized by the Hessians of a local coordinate change."
)

# A full-rank conormal can also be made independent by an integral shear.
Q4 = s.diag(1, 1, 1, 1)
L = I + C.subs(i, 1) * Z
block = (L * Q4 * L.T)[1:, 1:]
assert s.Matrix([row(block.applyfunc(s.re)), row(block.applyfunc(s.im))]).rank() == 2
print("Test of a rank-four conormal after an integral shear: PASS")

# Test both metric signatures and the integration by parts in (3.2).
# The coordinate chart is fixed. These are ambient matrix identities.
coords = s.symbols("t x1 x2 x3", real=True)
t, a, b, c = coords
mat = s.Matrix(
    [[t, a, b, c], [a, t * c, a**2, b * c], [b, a**2, t + a, b], [c, b * c, b, c**2]]
)
h = s.Matrix([[3, 1, 0, 0], [1, 2 + t, a, 0], [0, a, 4 + b, c], [0, 0, c, 3]])
assert h.subs(dict.fromkeys(coords, 0)).is_positive_definite
axis = s.eye(4)[:, 0]
for eps in [0, 1]:
    metric = h - (2 * eps / h.inv()[0, 0]) * axis * axis.T
    z(metric - (2 * eps / metric.inv()[0, 0]) * axis * axis.T - h)
S = mat[1:, 1:]
gamma = h[1:, 1:]
for mu, coord in enumerate(coords):
    rho = h[0, mu] * (1 if mu == 0 else 2)
    two_omega = -(h * mat.diff(coord)).trace()
    z(
        two_omega
        - (S * gamma.diff(coord)).trace()
        + rho
        + (gamma * S).trace().diff(coord)
    )
print("Both metric inversions and the potential identity: PASS")
