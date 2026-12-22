"""Independent finite checks of the examples in the paper. Python 3.10+.

Directed pair distances use only the permutation generators, with no free
inverse moves. The reset search uses the entire letter set on images.
This script is not part of any proof.
"""

from collections import deque
from itertools import product


def edge_times(generators, initial_arcs):
    """Least cost of a simultaneous shift giving each ordered arc."""
    d = dict.fromkeys(initial_arcs, 0)
    todo = deque(d)
    while todo:
        p, q = todo.popleft()
        for a in generators:
            edge = (a[p], a[q])
            if edge not in d:
                d[edge] = d[(p, q)] + 1
                todo.append(edge)
    return d


def partition(n, d, radius):
    """SCCs via forward reachability from every vertex, and the potential."""
    adj = [set() for _ in range(n)]
    for (x, y), r in d.items():
        if r <= radius:
            adj[x].add(y)
    reach = []
    for x in range(n):
        found, stack = {x}, [x]
        while stack:
            new = adj[stack.pop()] - found
            stack.extend(new)
            found.update(new)
        reach.append(found)
    classes = {frozenset(y for y in reach[x] if x in reach[y]) for x in range(n)}
    sources, sinks = set(classes), set(classes)
    cell = {x: c for c in classes for x in c}
    for x in range(n):
        for y in adj[x]:
            if cell[x] != cell[y]:
                sources.discard(cell[y])
                sinks.discard(cell[x])
    return classes, len(classes) + len(sources | sinks)


def odd(k):
    m = 2 * k
    n = m + 1
    a = tuple((x + 1) % m for x in range(m)) + (m,)
    b = (m,) + tuple(range(1, m)) + (0,)
    d = edge_times((a, b), [(1, k + 1)])
    before, phi = partition(n, d, n - 1)
    after, final = partition(n, d, n)
    closed = frozenset((0, k, m))
    assert not any(x in closed and y not in closed and r < n for (x, y), r in d.items())
    assert len(before) > 1 and len(after) == 1
    assert 2 == final <= phi - 2
    if n == 5:
        assert (phi, final) == (4, 2)
        assert before == {closed, frozenset((1, 3))}


def reset_length(n, letters):
    start = frozenset(range(n))
    distance = {start: 0}
    queue = deque([start])
    while queue:
        s = queue.popleft()
        if len(s) == 1:
            return distance[s]
        for a in letters:
            t = frozenset(a[x] for x in s)
            if t not in distance:
                queue.append(t)
                distance[t] = distance[s] + 1
    return None


def rank_two(n):
    g = tuple((x - 1) % n for x in range(n))
    f = (1,) + (0,) * (n - 1)
    assert reset_length(n, (g, f)) == 4


def point_diameter(n, gens):
    diameter = 0
    for start in range(n):
        seen, level, k = {start}, {start}, 0
        while len(seen) < n:
            level = {a[x] for x in level for a in gens} - seen
            assert level
            k += 1
            seen.update(level)
        diameter = max(diameter, k)
    return diameter


def check_jumps(n, times, d, rho):
    """Test the additional weak and strong counts at every step after d."""

    def counts(t):
        own, phi = partition(n, times, t)
        parent = list(range(n))

        def root(p):
            while parent[p] != p:
                p = parent[p]
            return p

        for (x, y), j in times.items():
            if j <= t:
                parent[root(x)] = root(y)
        return len(own), phi, len({root(i) for i in range(n)})

    c, phi, w = counts(d)
    assert w <= phi - c and phi <= n
    changed = False
    for t in range(d + 1, rho + 1):
        m, psi, z = counts(t)
        assert m < c and psi - m <= phi - c and psi + z + 2 <= phi + w
        assert psi + z + m + 3 <= phi + w + c
        changed |= z != w
        c, phi, w = m, psi, z
    return changed


def binary_layers(k, b):
    # All translations and the cyclic coordinate shift, with the layer lift.
    m = 1 << k
    n = m * b
    shift = tuple((2 * x % m) + (x >> (k - 1)) for x in range(m))
    base = [tuple(x ^ v for x in range(m)) for v in range(m)] + [shift]
    gens = [tuple(range(m, n)) + a for a in base]
    d = point_diameter(n, gens)
    assert d == 2 * b - 1
    times = edge_times(gens, [(0, 1)])
    radius = b * (k + 1) - 1
    assert len(partition(n, times, radius - 1)[0]) > b
    assert len(partition(n, times, radius)[0]) == b
    assert radius <= 2 * d + n // 2 - b
    assert radius <= d + (2 * n - 4 * b) // 3
    if n >= 3:
        assert radius + b <= d + (3 * n - 2) // 5
    # In these examples the weak partition can still change after d.
    if d < radius:
        changed = check_jumps(n, times, d, radius)
        if b == 1 and k >= 3:
            assert changed


def balanced_example():
    # 00,01,10,11 encoded as 0,1,2,3
    xflip, yflip = (2, 3, 0, 1), (1, 0, 3, 2)
    a, c = (1, 1, 2, 3), (0, 3, 0, 3)
    letters = (xflip, yflip, a, c)
    blocks = {frozenset((0, 1)), frozenset((2, 3))}
    d = edge_times((xflip, yflip), [(0, 1)])
    assert partition(4, d, 3) == (blocks, 4)
    for f, block in product(letters, blocks):
        assert sum(y in block for y in f) == len(block)
    assert len(set(c)) == 2 and len(set(a)) == 3
    assert {c[a[c[x]]] for x in range(4)} == {3}
    assert reset_length(4, letters) == 3
    assert reset_length(4, (xflip, yflip, a)) is None
    assert reset_length(4, (xflip, yflip, c)) is None


def layer_family(b):
    # The layer is the quotient by 5. The coordinate 4 denotes infinity.
    n = 5 * b

    def lift(base):
        return tuple(j + 5 if j + 5 < n else base[j % 5] for j in range(n))

    a = lift((1, 2, 3, 0, 4))
    c = lift((4, 1, 2, 3, 0))
    f = list(range(n))
    f[1] = 3
    if b > 1:
        f[0], f[5] = f[5], f[0]
    return a, c, tuple(f)


def layers(b):
    n = 5 * b
    a, c, f = layer_family(b)
    d = edge_times((a, c), [(1, 3)])
    blocks = {frozenset(range(5 * i, 5 * i + 5)) for i in range(b)}
    r = 6 * b - 1
    assert len(partition(n, d, r - 1)[0]) == b + 1
    assert partition(n, d, r) == (blocks, 2 * b)
    assert len(set(f)) == n - 1 and f.count(3) == 2 and f.count(1) == 0
    target = {n - 4, n - 2}
    assert min(t for (x, y), t in d.items() if y in target and x not in target) == r
    # Shortest test separating two states from a common layer.
    if b > 1:
        starts = [(x, y) for block in blocks for x, y in product(block, repeat=2) if x < y]
        tests = edge_times((a, c, f), starts)
        assert min(t for (x, y), t in tests.items() if (x >= n - 5) != (y >= n - 5)) == b - 1
        # A two-singular-letter extension, shorter than the best one-singular one.
        u = target
        for perm in [a] * (2 * b - 2) + [f] + [a] * b + [f]:
            u = {x for x in range(n) if perm[x] in u}
        assert u == {1, 3, 6}
    # Verify synchronization separately, by reverse reachability of the diagonal.
    rev = {}
    letters = (a, c, f)
    for x, y in product(range(n), repeat=2):
        for g in letters:
            rev.setdefault((g[x], g[y]), []).append((x, y))
    found = {(x, x) for x in range(n)}
    todo = list(found)
    while todo:
        for pair in rev.get(todo.pop(), ()):
            if pair not in found:
                found.add(pair)
                todo.append(pair)
    assert len(found) == n * n


def weak_partition_caution():
    a, c = (2, 3, 4, 5, 0, 1), (1, 0, 2, 3, 4, 5)
    seed = [(x, x ^ 1) for x in range(6)] + [(0, 2)]
    d = edge_times((a, c), seed)
    assert partition(6, d, 0)[1] == 6 and partition(6, d, 1)[1] == 5
    assert len(partition(6, d, 6)[0]) == 1


def combined_letters(t):
    """Two rank n-2 maps. Check the positive combination, graph and exact length."""
    n = 2 * t
    row_swap = tuple((x + t) % n for x in range(n))
    gamma = [row_swap] + [
        tuple(x + int(x % t == j) - int(x % t == j + 1) for x in range(n)) for j in range(t - 1)
    ]
    f = tuple(x - int(x % t == 1) for x in range(n))
    g = tuple(x + t if x in (0, 1) else x for x in range(n))
    assert len(set(f)) == len(set(g)) == n - 2
    assert all(f[x] // t == x // t and g[x] % t == x % t for x in range(n))
    assert [f.count(x) + g.count(x) - 2 for x in range(n)] == [
        2 * int(x == t) - 2 * int(x == 1) for x in range(n)
    ]
    times = edge_times(gamma, [(1, t)])
    assert set(times) == {
        (i, j) for i in range(n) for j in range(n) if i // t != j // t and i % t != j % t
    }
    assert len(partition(n, times, max(times.values()))[0]) == 1
    assert reset_length(n, gamma + [f, g]) == t * (t - 1) // 2 + 1


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so the assertions are enabled.")
    for n in range(3, 141):
        rank_two(n)
    print("Every rank-two example on 3 to 140 states has reset threshold 4.")
    for b in range(1, 6):
        for k in range(1, 7):
            binary_layers(k, b)
    print("Binary layers k=1..6, b=1..5 have point diameter 2b-1 and radius b(k+1)-1.")
    for t in range(3, 10):
        combined_letters(t)
    print("Two double-fibre letters give threshold t(t-1)/2+1 for t=3,...,9.")
    balanced_example()
    print("Balanced example has four states, two blocks and minimum reset length 3.")
    weak_partition_caution()
    print("Potential decreases by one before weak stabilization in the six-state example.")
    for k in range(2, 51):
        odd(k)
    print("Odd examples have radius n for n = 5,7,...,101.")
    for b in range(1, 31):
        layers(b)
    print("For b = 1,...,30 the layer examples have radius 6b-1 and synchronize.")
    print(
        "For b = 2,...,30 the first split costs b-1 and two f steps give an extension of length 3b."
    )


if __name__ == "__main__":
    main()
