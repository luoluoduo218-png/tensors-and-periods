"""Exact mixed-pole stress tests using rational interval partitions.
No upstream Euler value is inferred by this computation.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from cases import check, enum, recur


def integrate(data, order):
    # Evaluate the step function on the common refinement instead of
    # adding the masses of the original signed components.
    ends = sorted({s for a,b,g,r in data for s in (a,b)})
    total = positive = negative = Q(0)
    for g in range(order):
        for a,b in zip(ends,ends[1:]):
            h = sum(r for l,u,j,r in data if l <= a < u and g == j)
            total += (b-a)*h/order
            positive += (b-a)*max(h,0)/order
            negative += (b-a)*max(-h,0)/order
    return total,positive,negative


def intervals():
    endpoints = [Q(-3,2),Q(0),Q(1,3),Q(2),Q(9,4)]
    c = signed = changed = 0
    w = [Q(1,3),Q(-2,3),Q(5,6),Q(4,3)]
    edges = {(0,1):3,(1,2):1,(2,3):4,(0,3):2}
    allv = set(range(4))
    start = enum(w,edges,allv)
    original = [[Q(1),Q(2),Q(-3)],[Q(0),Q(8,3),Q(-2)]]
    for order in (2,4,6):
        atoms = [(a,b,g,r) for a,b in combinations(endpoints,2)
                 for g in (0,order-1) for r in (Q(-2),Q(1,2),Q(2))]
        for left,right in product(atoms,repeat=2):
            cells = [left,right]
            t,p,m = integrate(cells,order)
            check(t==p-m==sum((b-a)*r/order for a,b,_,r in cells),"anchor integral")
            if p and m:
                signed += 1
            pins = original[c%2]
            terms = [v*r for v,r in zip((Q(1,4),Q(1,4),Q(1,2)),pins)]
            pin = sum(terms)
            i = c % 4
            c += 1
            delta = pin+t
            final = w.copy()
            final[i] += delta
            induced = {e:h for e,h in edges.items() if i not in e}
            slope = recur(w,induced,allv-{i})
            check(enum(final,edges,allv)-start==delta*slope,"mixed-pole slope")
            if t*slope:
                changed += 1
            # A common upper pole for the signed increments.
            upper = w[i]+sum(max(z,0) for z in terms)+p
            check(upper==final[i]+sum(max(-z,0) for z in terms)+m,"signed difference translation")
    check(integrate([(Q(0),Q(2),1,1),(Q(1),Q(4),1,-1)],2)==
          (Q(-1,2),Q(1,2),Q(1)),"overlap regression")
    return (f"PASS mixed poles {c}, both signs {signed}, nonzero effect of time {changed}\n"
            "PASS half-open overlap, mass -1/2, positive 1/2, negative 1\n")


if __name__=="__main__":
    print(intervals(),end="")
