"""Check the unit-range extremizers obtained by fixing one pairwise order."""
from itertools import permutations, combinations
from fractions import Fraction

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

for k, expected_size, expected_sum, peak in (
    (3, 3, 8, Fraction(14, 5)),
    (4, 12, 328, Fraction(1960, 23)),
):
    orders = list(permutations(range(k)))
    pairs = list(combinations(range(k), 2))
    n = len(orders)
    mu = Fraction(n * len(pairs), 2 * (n - 1))
    for a, b in permutations(range(k), 2):
        chosen = [v for v in orders if v.index(a) < v.index(b)]
        j = len(chosen)
        assert j == expected_size
        # Count disagreements directly on the strings of constituent labels.
        h = 0
        for r, s in pairs:
            cnt = sum(v.index(r) < v.index(s) for v in chosen)
            if {r, s} == {a, b}:
                assert cnt in (0, j)
            elif {r, s}.isdisjoint({a, b}):
                assert 2 * cnt == j
            else:
                assert 3 * cnt in (j, 2 * j)
            h += 2 * cnt * (j - cnt)
        assert h == expected_sum
        assert mu * j * (j - 1) - h == peak
    print(f'{k} constituents, {k*(k-1)} choices, support {j}, H={h}, gap={peak}')
