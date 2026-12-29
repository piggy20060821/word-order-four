"""Reproduce the two range-normalized stability bounds with exact arithmetic.
Run the outer-set computation first to check the input tables against the metrics.
"""
import csv
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from pathlib import Path

if not __debug__:
    raise SystemExit("Run Python with assertions enabled.")

def verify(n, A, B, mu, rate, gamma, expected_triples, minimum, span):
    proper = set(range(1, n))
    C, K = {}, {}
    with (Path(__file__).parent/f'coefficients{n}.csv').open() as file:
        table = csv.reader(file)
        assert next(table) == ['i','j','M','W','C']
        pairs = set()
        for row in table:
            i, j, M, W, c = map(int, row)
            assert 1 <= i <= j <= n and (i,j) not in pairs
            pairs.add((i,j))
            mean = mu*i*(j-1)
            assert M >= W and c == (A+B)*mean-A*M-B*W and c >= 0
            if j == n:
                assert M == W == mean
                continue
            C[i,j] = C[j,i] = c
            K[i,j] = K[j,i] = mean-W
        assert len(pairs) == n*(n+1)//2
    assert len(C) == len(K) == (n-1)**2
    # Average the given prefix placement and the reverse of its list.
    def reflect(F):
        return {(i,j):(v+F[n-i,n-j])/Q(2) for (i,j),v in F.items()}
    C, K = reflect(C), reflect(K)
    assert min(x for x in C.values() if x > 0) == gamma
    assert 0 < rate <= B
    total = 0
    ratios = []
    # fu and fv count the allowable layers at the top and the bottom.
    for fu, fv, swap in product((1,2), (1,2), (False,True)):
        U, V = set(range(1,fu+1)), set(range(n-fv,n))
        E = C.copy()
        for size,i,j in [(fu,1,2),(fv,n-1,n-2)]:
            if size == 1:
                E[i,j] += A
                E[j,i] += A
                E[j,j] += 2*A
        if swap:
            U,V = V,U
        for i,j in product(proper,repeat=2):
            if not ({i,j} <= U or {i,j} <= V):
                assert E[i,j] >= gamma
        # On the cone t(U) >= t(V), these singleton and paired rays suffice.
        rays = [(i,) for i in sorted(proper-V)]
        rays += list(product(sorted(U),sorted(V)))
        def gram(M):
            return {(x,y):sum(M[i,j] for i in x for j in y)
                    for x,y in product(rays,repeat=2)}
        e,k = gram(E),gram(K)
        w = {x:len(x) for x in rays}
        u = {x:len(set(x)-U) for x in rays}
        for x,y,z in combinations_with_replacement(rays,3):
            lhs = e[x,y]*w[z]+e[y,z]*w[x]+e[z,x]*w[y]
            rhs = k[x,y]*u[z]+k[y,z]*u[x]+k[z,x]*u[y]
            assert lhs >= rate*rhs, (fu,fv,swap,x,y,z,lhs,rhs)
            if rhs > 0:
                ratios.append(lhs/rhs)
            total += 1
    assert total == expected_triples and min(ratios) == minimum
    assert A/rate == span
    print(f'N={n}, gamma={gamma}, {total} triples, minimum positive-denominator ratio {min(ratios)}')
    print(f'  rate {rate}, residual range factor {span}, midpoint error factor {span/2}')

verify(6,2,3,Q(9,5),Q(10,11),1,420,Q(10,11),Q(11,5))
verify(24,49,66,Q(72,23),Q(49,4),32,20250,Q(12489,971),Q(4))
