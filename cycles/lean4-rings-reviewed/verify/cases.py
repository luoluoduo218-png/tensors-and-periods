"""Small exact checks, independent of the Lean implementation."""
from itertools import combinations
from math import prod


def check(v, msg):
    if not v:
        raise RuntimeError(msg)


def subsets(items):
    for k in range(len(items)+1):
        yield from combinations(items, k)


def acyclic(n, edges):
    parent = list(range(n))
    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i
    for i, j in edges:
        x, y = root(i), root(j)
        if x == y:
            return False
        parent[y] = x
    return True


def stripping(n, edges):
    live = set(edges)
    while live:
        for v in range(n):
            incident = [e for e in live if v in e]
            if len(incident) == 1:
                live.remove(incident[0])
                break
        else:
            return False
    return True


def enum(w, weights, vertices):
    total = 0
    for m in subsets([e for e in weights if set(e) <= vertices]):
        meet = {v for edge in m for v in edge}
        if len(meet) == 2*len(m):
            total += prod(-weights[e]**2 for e in m)*prod(w[k] for k in vertices-meet)
    return total


def recur(w, weights, vertices):
    if not vertices:
        return 1
    i = max(vertices)
    rest = vertices-{i}
    v = w[i]*recur(w, weights, rest)
    for j in rest:
        if (j,i) in weights:
            v -= weights[j,i]**2*recur(w, weights, rest-{j})
    return v


def det(w, weights, vertices):
    # Bareiss elimination over integers, including zero pivots.
    labels = sorted(vertices)
    a = [[w[i] if i == j else weights.get(tuple(sorted((i,j))),0)
          for j in labels] for i in labels]
    sign = pre = 1
    for k in range(len(a)-1):
        if a[k][k] == 0:
            swap = next((i for i in range(k+1,len(a)) if a[i][k]),None)
            if swap is None:
                return 0
            a[swap],a[k] = a[k],a[swap]
            sign = -sign
        for i in range(k+1,len(a)):
            for j in range(k+1,len(a)):
                x = a[k][k]*a[i][j]-a[k][j]*a[i][k]
                check(x % pre == 0, "nonexact Bareiss step")
                a[i][j] = x//pre
        pre = a[k][k]
    return sign*a[-1][-1]


def cases():
    summaries = []
    totals = [0]*5
    for shape, sizes in [("rim",range(3,10)),("complete",range(3,6))]:
        for n in sizes:
            allv = set(range(n))
            pairs = set(combinations(range(n),2))
            rim = [(i,i+1) for i in range(n-1)]+[(0,n-1)]
            fan = {(0,j) for j in range(2,n-1)}
            other = {(i,j) for i,j in pairs if i > 0 and j >= i+2}
            check(set(rim)|fan|other == pairs and len(rim)+len(fan)+len(other)==len(pairs),
                  "pair coverage")
            check(len(other)==(n-3)*(n-2)//2, "extra count")
            # Non-symmetric, signed endpoint fees on ALL pairs, including absent packets.
            mu = {(i,j):2*i-3*j+1 for i,j in pairs}
            nu = {(i,j):5*j-i-4 for i,j in pairs}
            unary = [i-2 for i in range(n)]
            def paid(edges):
                row = unary.copy()
                for i,j in edges:
                    row[i] += mu[i,j]
                    row[j] += nu[i,j]
                return row
            w0 = paid(pairs)
            check(w0 == [unary[i]+sum(mu[i,j] for j in range(i+1,n))+
                         sum(nu[j,i] for j in range(i)) for i in range(n)], "endpoint orientation")
            if n==4:
                check(paid(set(rim)|fan)!=w0, "square (1,3) must contribute")
            counter = [0]*5
            def compare(w, E, V):
                check(acyclic(n, E)==stripping(n, E),"cycle criterion")
                left = enum(w,E,V)
                check(left==recur(w,E,V),"two matching evaluations")
                counter[1] += 1
                if acyclic(n,E):
                    check(left==det(w,E,V),"forest determinant")
                    counter[2] += 1
                return left
            for used in subsets(rim if shape=="rim" else sorted(pairs)):
                weights = {(i,j):1+(i+3*j)%4 for i,j in used}
                cycle = not acyclic(n,used)
                if shape=="rim":
                    check(cycle==(len(used)==n),"full cycle only")
                counter[0] += 1
                for w in [w0,[0]*n,[(-1)**k*(k%4) for k in range(n)]]:
                    p = compare(w,weights,allv)
                    for i in range(n):
                        v = allv-{i}
                        keep = {e:c for e,c in weights.items() if i not in e}
                        m = compare(w,keep,v)
                        if shape=="rim":
                            check(acyclic(n,keep),"a deletion must leave a forest")
                        for change in [-3,0,2]:
                            x = w.copy()
                            x[i] += change
                            q = recur(x,weights,allv)
                            check(q-p == change*m,"signed derivative")
                            check((q+int(cycle)*17)-(p+int(cycle)*17)==change*m,
                                  "arbitrary cycle constant")
                            counter[3] += 1
                        star = {e:c for e,c in weights.items() if i in e}
                        x = [1]*n
                        x[i] = w[i]
                        top = recur(x,star,allv)
                        x[i] -= 5
                        check(acyclic(n,star) and top-recur(x,star,allv)==5, "star price")
                        counter[4] += 1
            summaries.append(f"PASS {shape} vertices={n} counts={counter}")
            totals = [a+b for a,b in zip(totals,counter)]
    keys = ["supports","matching cross-checks","forest determinants",
            "signed increments","star calibrations"]
    return "\n".join(summaries+[f"PASS total {k}: {v}" for k,v in zip(keys,totals)])+"\n"


if __name__ == "__main__":
    print(cases(),end="")
