"""简单环公式的有限代数检验。仅需 Python 3.10 或更新版本的标准库。

不调用上同调求值器或零点表。有限群部分取一个模拟共轭谱对。
所有断言只检验有限恒等式，不能代替解析与上同调证明。
"""
from functools import lru_cache
from itertools import product
from math import prod


def path(w, e):
    """路径匹配和，按最后一个顶点是否配对递推。"""
    if not w:
        return 1
    prev, cur = 1, w[0]
    for weight, energy in zip(w[1:], e, strict=True):
        prev, cur = cur, weight*cur - energy*prev
    return cur


def cycle(w, e):
    """以闭边是否入选分成两条路径。"""
    return path(w, e[:-1]) - e[-1]*path(w[1:-1], e[1:-2])


def check_cubes(n):
    # 全环混合差分和轴 n 加标记的差分。基点都保留闭边能量。
    mu = [3*i+2 for i in range(n)]
    nu = [5*i+3 for i in range(n)]
    tau = 7
    mixed, marked = 0, 0
    targets = {-1: [], 1: []}
    for bits in product((0, 1), repeat=n):
        sign = (-1)**(n-sum(bits))
        w = [2*i-5 for i in range(n)]
        e = [3*i+1 for i in range(n)]
        for i, inc in enumerate(bits[:-1]):
            w[i] += inc*mu[i]
            w[i+1] += inc*nu[i]
            e[i] += inc*(i+4)**2
        w_pin = w.copy()
        w_pin[-1] += bits[-1]*tau
        marked += sign*cycle(w_pin, e)
        w[0] += bits[-1]*mu[-1]
        w[-1] += bits[-1]*nu[-1]
        e[-1] += bits[-1]*(n+3)**2
        mixed += sign*cycle(w, e)
        # 忽略截断尾项，每个坐标只追踪原始谱包的系数。
        for sigma in (-1, 1):
            first = (1 if sigma == -1 else 0) + sigma*bits[0]
            corner = (first,) + tuple(1-i for i in bits[1:])
            if all(corner):
                assert corner == (1,)*n
                targets[sigma].append((bits, sign))
    assert mixed == prod(mu[:-1])*nu[-1] + prod(nu[:-1])*mu[-1]
    assert marked == tau*prod(mu[:-1])
    for sigma, found in targets.items():
        assert found == [((int(sigma == 1),)+(0,)*(n-1), sigma*(-1)**(n-1))]


# 二阶实矩阵用四个行优先的整数表示。
ID = (1, 0, 0, 1)


def mm(a, b):
    x, y, z, w = a
    s, t, u, v = b
    return (x*s+y*u, x*t+y*v, z*s+w*u, z*t+w*v)


def tr(a):
    return a[0]+a[3]


def adj(a):
    return (a[0], a[2], a[1], a[3])


def forward(mats):
    out = ID
    for a in mats:
        out = mm(a, out)
    return out


def exact_mean(values):
    q, remainder = divmod(sum(values), len(G))
    assert not remainder
    return q


# 正方形的八个对称，带符号置换矩阵。
G = tuple(m for m in product((-1, 0, 1), repeat=4) if mm(adj(m), m) == ID)
assert len(G) == 8


def profile(a):
    return {g: 2*tr(mm(a, g)) for g in G}


def convolution(u, v):
    return {g: exact_mean(u[h]*v[mm(adj(h), g)] for h in G) for g in G}


def hat(u):
    return tuple(exact_mean(u[g]*adj(g)[k] for g in G) for k in range(4))


def energy(a):
    # 唯一的一对共轭位置，取相同实矩阵。两份权重各为 1/2。
    return sum(x*x for x in a)


def check_spectrum(mats):
    u = profile(mats[0])
    for a in mats[1:-1]:
        u = convolution(u, profile(a))
    assert hat(u) == forward(mats[:-1])
    closed = mats[:-1]+[adj(mats[-1])]
    h = tr(forward(closed))
    assert 2*h == energy(tuple(x+y for x, y in zip(hat(u), mats[-1]))) \
        - energy(hat(u)) - energy(mats[-1])
    for i in range(len(closed)):
        shift = closed[i:]+closed[:i]
        assert tr(forward(shift)) == h
        assert tr(forward([adj(a) for a in reversed(shift)])) == h
    return h


def check_square(p, q):
    mats = [p, q, adj(q), p]
    h = check_spectrum(mats)
    e = list(map(energy, mats))
    assert h == energy(mm(q, p))
    gap = energy(p)*energy(q) - energy(mm(q, p))
    assert cycle([0]*4, e)-2*h == 2*gap >= 0


def det_quadratic(rows, d):
    """在 j²=−d 上按第一行展开子式，x+yj 用整数对 (x,y) 表示。"""
    @lru_cache(None)
    def minor(cols):
        if not cols:
            return (1, 0)
        row = rows[len(rows)-len(cols)]
        real = imag = 0
        for k, col in enumerate(cols):
            x, y = row[col]
            if x == y == 0:
                continue
            u, v = minor(cols[:k]+cols[k+1:])
            real += (-1)**k*(x*u-d*y*v)
            imag += (-1)**k*(x*v+y*u)
        return (real, imag)
    return minor(tuple(range(len(rows))))


def check_phase(w, e, h):
    # T=2h。用 D=diag(1,E1^(-1/2),(E1 E2)^(-1/2),...) 作 D^-1 M D。
    # 路径上侧变成 1，下侧为 E_i。再把第一行乘 P=∏_{i<n} E_i 清分母。
    n, P = len(w), prod(e[:-1])
    assert min(e) > 0
    a = (-1)**n*h
    d = P*e[-1]-a*a
    assert d >= 0
    rows = [[(0, 0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        rows[i][i] = (w[i], 0)
        if i+1 < n:
            rows[i][i+1] = (1, 0)
            rows[i+1][i] = (e[i], 0)
    rows[0] = [(P*x, P*y) for x, y in rows[0]]
    rows[0][-1] = (a, 1)
    rows[-1][0] = (a, -1)
    assert det_quadratic(rows, d) == (P*(cycle(w, e)-2*h), 0)


def main():
    if not __debug__:
        raise RuntimeError("请勿关闭 assert")
    a = (1, 2, 0, 1)
    b = (2, 0, 1, -1)
    assert mm(a, b) != mm(b, a)
    # 这组输入的第三矩阵能区分两种乘法次序。
    c = (0, 1, 0, 0)
    assert check_spectrum([a, b, c]) != tr(mm(adj(c), mm(a, b)))
    check_square(a, b)
    for n in range(3, 13):
        check_cubes(n)
        mats = [((2*i+1) % 7 - 2, i % 4 + 1, 3 - i % 5, (-1)**i)
                for i in range(n)]
        h = check_spectrum(mats)
        e = list(map(energy, mats))
        assert abs(h)**2 <= prod(e)
        heights = [j-3 for j in range(n)]
        for w in (heights, [0]*n):
            check_phase(w, e, h)
            # 相位两端、零修正以及负修正。
            for sign in (-1, 0, 1):
                check_phase(w, [1]*n, sign)
        if n % 2:
            assert cycle([0]*n, e) == 0
        else:
            assert (-1)**(n//2)*(cycle([0]*n, e)-2*h) >= 0
        print(f"n={n:2d}   角点 {2**n:4d}   T={2*h:9d}   混合差分、卷积、行列式通过")


if __name__ == "__main__":
    main()
