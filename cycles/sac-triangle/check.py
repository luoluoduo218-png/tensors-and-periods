"""三角形公式的有限检验，仅需 Python 3.10 以上的标准库。

不访问网络，不计算 Artin 零点，不验证框架公理和极限论证。
"""
from collections import Counter
from fractions import Fraction
from itertools import product


def check_masses_and_corners():
    # 每个字符是独立的不定元。A,a 等依次是三条边的 μ,ν 增量。
    # d,e,f 分别是整份能量的改变量，不要求它对增量线性。
    def mixed(third_is_pin):
        coeff = Counter()
        for i, j, k in product((0, 1), repeat=3):
            sign = (-1)**(3-i-j-k)
            w1 = "x" + i*"A" + (0 if third_is_pin else k)*"C"
            w2 = "y" + i*"a" + j*"B"
            w3 = "z" + j*"b" + k*("P" if third_is_pin else "c")
            for monomial in product(w1, w2, w3):
                coeff["".join(sorted(monomial))] += sign
            for width, energy in [(w3, "D" + i*"d"), (w1, "E" + j*"e"),
                                  (w2, "F" + (0 if third_is_pin else k)*"f")]:
                for monomial in product(width, energy):
                    coeff["".join(sorted(monomial))] -= sign
        return {m: val for m, val in coeff.items() if val}

    assert mixed(False) == {"ABc": 1, "Cab": 1}
    assert mixed(True) == {"ABP": 1}
    # 只追踪谱包的固定部分。余下部分是截断尾项，理论中单独估计。
    for right in (False, True):
        start = (int(not right), 1, 1)
        inc = (1 if right else -1, -1, -1)
        surviving = []
        for corner in product((0, 1), repeat=3):
            packet = tuple(b+i*a for b, i, a in zip(start, corner, inc))
            if all(packet):
                assert packet == (1, 1, 1)
                surviving.append((corner, (-1)**(3-sum(corner))))
        assert surviving == [((int(right), 0, 0), 1 if right else -1)]
    print("质量差分、标记路径与两个立方体的角点符号通过")


def affine_group(d):
    # N=2d 为二的幂。仿射元 (s,b) 在对径差基上的带符号置换。
    N = 2*d
    return {(s, b): tuple(((s*j+b) % d, (-1)**(((s*j+b) % N)//d))
                          for j in range(d))
            for s in range(1, N, 2) for b in range(N)}


def compose(g, h, N):
    s, b = g
    t, c = h
    return s*t % N, (s*c+b) % N


def test_function(g_matrix, i, j):
    # d tr(E_ij ρ(g)) = d ρ(g)_{ji}。
    row, sign = g_matrix[i]
    return len(g_matrix)*sign if row == j else 0


def fourier(group, values):
    # ρ(g)^(-1)=ρ(g)^T。延迟除法，直至所有整数项已求和。
    d = len(next(iter(group.values())))
    result = [[0]*d for _ in range(d)]
    for g, cols in group.items():
        for j, (i, sign) in enumerate(cols):
            result[j][i] += sign*values[g]
    return [[Fraction(v, len(group)) for v in row] for row in result]


def unit(d, i, j):
    return [[int((a, b) == (i, j)) for b in range(d)] for a in range(d)]


def check_group(n):
    d = 2**n
    group = affine_group(d)
    assert len(group) == 2*d*d
    for i, j in product(range(d), repeat=2):
        values = {g: test_function(R, i, j) for g, R in group.items()}
        assert sum(values.values()) == 0
        assert fourier(group, values) == unit(d, i, j)
    # 直接在群上卷积。p 对应 E_01，q 对应 E_10，q̂ p̂=E_11。
    # 错把先后次序换过来会得到 E_00。
    conv = Counter()
    for g, R in group.items():
        for h, S in group.items():
            conv[compose(g, h, 2*d)] += test_function(R, 0, 1)*test_function(S, 1, 0)
    normalized = {g: Fraction(conv[g], len(group)) for g in group}
    assert fourier(group, normalized) == unit(d, 1, 1)
    print(f"n={n}  |G|={len(group)}  {d*d} 个矩阵单位与群卷积次序通过")


def check_tensor(n, r):
    d = 2**n
    # 枚举所有相接的元素，旧权重由逐位是否三者全等独立计算。
    agreement = [[n-(i ^ j).bit_count() for j in range(d)] for i in range(d)]
    weights = [[r**e for e in row] for row in agreement]
    total = 0
    for i, j, k in product(range(d), repeat=3):
        same = sum(((i >> a) & 1) == ((j >> a) & 1) == ((k >> a) & 1)
                   for a in range(n))
        new = Fraction(weights[i][j]*weights[j][k]*weights[k][i], r**n)
        assert new == r**(2*same)
        total += new
    assert total == (2*r*r+6)**n

    # 一组非对称稠密输入。按迹的指标次序与直接逐项收缩分别计算。
    X = [[(3*i+j+2) % 7-3 for j in range(d)] for i in range(d)]
    Y = [[(i+4*j+3) % 11-5 for j in range(d)] for i in range(d)]
    Z = [[(i*j+2*i-j+7) % 13-6 for j in range(d)] for i in range(d)]
    def weighted(M):
        return [[M[i][j]*weights[i][j] for j in range(d)] for i in range(d)]

    def matmul(A, B):
        return [[sum(a*b for a, b in zip(row, col)) for col in zip(*B)]
                for row in A]

    q, p, z = weighted(X), weighted(Y), list(zip(*weighted(Z)))
    prod = matmul(q, p)
    trace = Fraction(sum(prod[i][k]*z[i][k] for i, k in product(range(d), repeat=2)),
                     r**n)
    direct = sum(r**(2*(n-((i ^ j) | (j ^ k)).bit_count()))*X[i][j]*Y[j][k]*Z[k][i]
                 for i, j, k in product(range(d), repeat=3))
    assert trace == direct
    print(f"n={n}  r={r}  {d**3} 项与稠密收缩通过，权重和 {total}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("请用默认模式运行，勿关闭 assert")
    check_masses_and_corners()
    for n in (1, 2, 3, 4):
        check_group(n)
    for n, r in [(1, 2), (2, 3), (3, 5), (4, 7), (5, 11)]:
        check_tensor(n, r)
