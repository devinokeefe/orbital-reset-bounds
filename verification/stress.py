"""Finite counterexample search, independent of Lean. Python 3.10+.

This optional program uses only the standard library. It enumerates small
preorders, directed graph growths and complete automata. It neither samples
from the desired conclusion nor uses any length cutoff in the reset BFS.
"""

import argparse
from collections import Counter, deque
from itertools import combinations, permutations, product


def bits(x):
    while x:
        i = x & -x
        yield i.bit_length() - 1
        x -= i


def tabulate(gens):
    """For each state subset and each generator tabulate its forward image."""
    table = []
    for g in gens:
        dest = [0] * (1 << len(g))
        for s in range(1, len(dest)):
            j = s & -s
            dest[s] = dest[s - j] | (1 << g[j.bit_length() - 1])
        table.append(dest)
    return table


def generators(n):
    p = list(permutations(range(n)))[1:]  # omit identity, a free self-loop
    transitive = []
    for k in range(1, len(p) + 1) if n < 4 else (1, 2):
        for letters in combinations(p, k):
            orbit = {0}
            while True:
                u = orbit | {a[x] for x in orbit for a in letters}
                if u == orbit:
                    break
                orbit = u
            if len(orbit) == n:
                transitive.append(letters)
    return transitive


def closure(rows):
    a = list(rows)
    for k, row in enumerate(a):
        bit = 1 << k
        for i, t in enumerate(a):
            if t & bit:
                a[i] |= row
    return tuple(a)


def transpose(rows):
    return tuple(
        sum(1 << x for x, row in enumerate(rows) if (row >> y) & 1) for y in range(len(rows))
    )


def parts(fwd):
    back = transpose(fwd)
    comps = frozenset(a & b for a, b in zip(fwd, back))
    sinks = frozenset(a for a, b in zip(fwd, back) if a & b == a)  # sinks
    sources = frozenset(b for a, b in zip(fwd, back) if a & b == b)  # sources
    return comps, sources, sinks


def weight(c, s, t):
    """Truncated count for the diameter estimate."""
    return min(5 * len(c), 3 * len(c) + len(s | t) + len(s) + len(t))


def changes(n, relations):
    """One old preorder up to relabelling, all candidate new preorders.
    Include every permutation preserving the old-to-new relation.
    These generate a transitive group iff some eligible generators do.
    """
    perms = list(permutations(range(n)))

    def mask(r):
        return sum(row << (n * i) for i, row in enumerate(r))

    def relabel(r, g):
        return sum(1 << (g[x] * n + g[y]) for x, row in enumerate(r) for y in bits(row))

    todo = {mask(r) for r in relations}
    cases = [(mask(r), *parts(r)) for r in relations]
    checked = covered = tight = scarce = 0
    for old in relations:
        old_mask = mask(old)
        if old_mask not in todo:
            continue
        images = [(g, relabel(old, g)) for g in perms]
        todo.difference_update(m for _, m in images)
        c, s, t = parts(old)
        for new_mask, cc, ss, tt in cases:
            if len(cc) >= len(c) or old_mask & ~new_mask:
                continue
            checked += 1
            orbit = {0}
            while len(orbit) < n:
                step = orbit | {g[x] for g, m in images if not m & ~new_mask for x in orbit}
                if step == orbit:
                    break
                orbit = step
            if len(orbit) < n:
                continue
            covered += 1
            delta = weight(c, s, t) - weight(cc, ss, tt)
            assert delta >= 5
            tight += delta == 5
            assert len(s) >= len(ss) and len(t) >= len(tt) and len(s | t) >= len(ss | tt)
            if len(c) > len(s | t) and len(c) == len(cc) + 1:
                scarce += 1
                assert len(s | t) + len(s) + len(t) >= len(ss | tt) + len(ss) + len(tt) + 2
    assert not todo
    print(
        f"Preorder transitions n={n}: candidates={checked}, transitive={covered}, "
        f"drop five={tight}, one merge with interior={scarce}",
        flush=True,
    )


def codes():
    """Enumerate all labelled reflexive relations on up to five points.
    Retain exactly those that are transitive and check the coding lemma.
    """
    for n in range(1, 6):
        rows = [tuple(s for s in range(1 << n) if (s >> i) & 1) for i in range(n)]
        count = nonsym = tight = ideals = 0
        relations = []
        for r in product(*rows):
            if r != closure(r):
                continue
            count += 1
            relations.append(r)
            c, a, b = parts(r)
            if a == b:
                continue
            nonsym += 1
            width = len(c) + len(a | b) - 4
            assert width >= 0
            images = set()
            p, q = min(a - b), min(b - a)
            for s in range(1, (1 << n) - 1):
                if any(((s >> i) & 1) == 0 and r[i] & s for i in range(n)):
                    continue
                code = tuple(bool(u & s) for u in sorted(c - {p, q}))
                code += tuple(bool((p if u & s else q) & s) for u in sorted((a | b) - {p, q}))
                assert len(code) == width and code not in images, (n, r, s)
                images.add(code)
            ideals += len(images)
            assert len(images) <= 1 << width
            tight += len(images) == 1 << width
        print(
            f"Preorders n={n}: total={count}, asymmetric-pair={nonsym}, "
            f"coded sets={ideals}, equality cases={tight}",
            flush=True,
        )
        changes(n, relations)


def point_diameter(n, gens):
    d = 0
    for start in range(n):
        orbit = {start}
        steps = 0
        while len(orbit) < n:
            orbit |= {a[x] for x in orbit for a in gens}
            steps += 1
            assert steps < n
        d = max(d, steps)
    return d


def graph_cache(n):
    arcs = list(permutations(range(n), 2))
    loc = {e: i for i, e in enumerate(arcs)}
    profiles = []
    for s in range(1 << len(arcs)):
        rows = [1 << x for x in range(n)]
        heads = Counter()
        for i in bits(s):
            x, y = arcs[i]
            rows[x] |= 1 << y
            heads[y] += 1
        weak = frozenset(closure(a | b for a, b in zip(rows, transpose(rows))))
        c, p, q = parts(closure(rows))
        phi = len(c) + len(p | q)
        h = max(heads.values(), default=0)
        profiles.append((weak, c, phi, p, q, h))
    shifts = {}
    for g in list(permutations(range(n)))[1:]:
        move = [1 << loc[g[x], g[y]] for x, y in arcs]
        images = [0]
        for x in move:
            images += [s | x for s in images]
        shifts[g] = images
    return loc, profiles, shifts


def final_profiles(n, profiles, shifts, gens, counters):
    """Use actual arc stabilization, even when SCCs might stabilize sooner."""
    tab = [shifts[g] for g in gens]

    def step(s):
        out = s
        for t in tab:
            out |= t[s]
        return out

    d = point_diameter(n, gens)
    answers = [None]
    for e in range(1, len(profiles)):
        chain = [profiles[e]]
        cur = e
        while (v := step(cur)) != cur:
            chain.append(profiles[v])
            cur = v
        weak, c, phi = chain[-1][:3]
        b = len(weak)
        m = n // b
        h = chain[0][5]
        assert c == weak and phi == 2 * b and 2 <= h + 1 <= m
        assert all(w.bit_count() == m for w in weak)
        j = next(i for i, s in enumerate(chain) if s[0] == weak)
        rho = next(i for i, s in enumerate(chain) if s[1] == weak)
        assert j <= n - b - 1 and rho <= n - 1 + (n - b * (h + 1)) // 2
        assert rho <= 2 * d + n // 2 - b
        assert rho <= d + (2 * n - 4 * b) // 3
        if n >= 3:
            assert rho + b <= d + (3 * n - 2) // 5
            _, cd, _, sd, td, _ = chain[min(d, len(chain) - 1)]
            assert weight(cd, sd, td) <= 3 * n - 2
        if 3 * d <= n + b + 2 or (n >= 3 and 5 * d <= 2 * n + 6):
            assert rho + b <= n
        if h >= 2:
            if 2 * d <= n + b * (h - 1) + 1:
                assert rho + b <= n
            assert rho <= d + (n - b * (h + 1)) // 2
        for u in range(d, rho):
            w0, c0, x0, p0, q0, _ = chain[u]
            w1, c1, x1, p1, q1, _ = chain[u + 1]
            counters["post-diameter steps"] += 1
            counters["post-diameter weak mergers"] += w0 != w1
            assert len(p0 | q0) >= len(p1 | q1)
            assert weight(c1, p1, q1) + 5 <= weight(c0, p0, q0)
            assert x1 + len(w1) + 2 <= x0 + len(w0)
            assert x1 + len(w1) + len(c1) + 3 <= x0 + len(w0) + len(c0)
        assert all(len(chain[i + 1][1]) < len(chain[i][1]) for i in range(d, rho))
        for t in range(m.bit_length() - 1):
            time = 2 * d + t * (d + 1)
            assert rho <= time + b * (m // (2 ** (t + 1))) - b
            if time < rho:
                assert min(y.bit_count() for y in chain[time][1]) >= 2 ** (t + 1)
        if m < h + 3:
            assert rho <= n - 1
        assert chain[min(n - 1, len(chain) - 1)][2] <= n - b * (h - 1)
        for k in range(j, rho):
            _, old, v, p, q, _ = chain[k]
            _, new, w, r, t, _ = chain[k + 1]
            lp = {a for a in p if a.bit_count() == min(map(int.bit_count, p))} - r
            lq = {a for a in q if a.bit_count() == min(map(int.bit_count, q))} - t
            assert lp and lq and lp.isdisjoint(lq)
            loss = len((p | q) - (r | t))
            assert v - w >= loss >= 2
            counters["steps"] += 1
            counters["tight drop"] += v - w == 2
            counters["same SCC count"] += len(new) == len(old)
            counters["one merger"] += len(old) == len(new) + 1
            counters["several mergers"] += len(old) >= len(new) + 2
            counters["joint absorption"] += any(
                any(a & z for a in lp) and any(a & z for a in lq) for z in new
            )
        counters["growths"] += 1
        counters["disconnected"] += b > 1
        counters["max radius"] = max(counters["max radius"], rho)
        answers.append((weak, rho))
    return answers


def min_reset(all_states, maps):
    # FIFO exploration through all reachable images until the first singleton.
    todo = deque([(all_states, 0)])
    seen = {all_states}
    while todo:
        s, d = todo.popleft()
        for a in maps:
            u = a[s]
            if u in seen:
                continue
            if u & (u - 1) == 0:
                return d + 1
            seen.add(u)
            todo.append((u, d + 1))
    return None


def best_bound(n, r):
    m = r - 2
    t, eps = divmod(r - 1, 2)
    return min(
        [r + 2 + m * (n + t)]
        + [r + 2 + m * (n + t - s) + (1 << (2 * s + eps - 2)) for s in range(1, t + 1)]
    )


def automata(n, families, answer, gen_letters, data, compare=False):
    full = (1 << n) - 1
    base = tuple(tabulate(gen_letters))
    point = point_diameter(n, gen_letters)
    shapes, others, seeds, maps = families

    def test(x, y, extra):
        e, r = seeds[x]
        if y is not None and not extra:
            e1, r1 = seeds[y]
            e |= e1
            r = min(r, r1)
        weak, rho = answer[e]
        b = len(weak)
        if extra and any(sum(1 for z in y if (s >> z) & 1) != s.bit_count() for s in weak):
            return
        d = min_reset(full, base + ((maps[x], maps[y]) if y is not None else (maps[x],)))
        tag = "balanced extra" if extra else "all one-point"
        data[tag + " tested"] += 1
        if b == 1:
            assert d is not None
        if compare and not extra:
            from construct import image, reset

            letters = gen_letters + (x,) + ((y,) if y is not None else ())
            try:
                word = reset(letters)
            except ValueError as exc:
                assert d is None and "not synchronizing" in str(exc)
                data["correctly rejected"] += 1
            else:
                assert d is not None and d <= len(word)
                assert len(image(letters, word)) == 1
                assert len(word) <= (1 if r == 1 else best_bound(n, r))
                data["witnesses checked"] += 1
        if d is None:
            data[tag + " nonsync"] += 1
            return
        data[tag + " sync"] += 1
        data["sync disconnected"] += b > 1
        data["max threshold"] = max(data["max threshold"], d)
        if r == 1:
            assert d == 1
        else:
            assert d <= min(best_bound(n, r), r + 2 + (r - 2) * (rho + 1) + (b - 1) ** 2)
            if (
                r * (2 * n + r) <= 2 * n * n
                or 5 * point <= 2 * n + 6
                or 3 * point <= n + b + 2
                or (n - r >= 2 and 2 * point <= n + b * (n - r - 1) + 1)
            ):
                assert d <= (n - 1) ** 2
                if compare and not extra:
                    assert len(word) <= (n - 1) ** 2

    for x in shapes:
        test(x, None, False)
        for y in others:
            test(x, y, True)
    for x, y in combinations(shapes, 2):
        test(x, y, False)


def small(compare=False):
    for n in (2, 3, 4):
        loc, profiles, shifts = graph_cache(n)
        gens = generators(n)
        graph, dfa = Counter(), Counter()
        shapes, others, seeds = [], [], {}
        for f in product(range(n), repeat=n):
            d = [x for x in set(f) if f.count(x) > 1]
            if len(d) == 1:
                shapes.append(f)
                seeds[f] = (sum(1 << loc[x, d[0]] for x in range(n) if x not in f), len(set(f)))
            elif d:
                others.append(f)
        maps = dict(zip(shapes + others, tabulate(shapes + others)))
        for g in gens:
            ans = final_profiles(n, profiles, shifts, g, graph)
            if n > 2:
                automata(n, (shapes, others, seeds, maps), ans, g, dfa, compare)
        print(f"Graph n={n}, generator sets={len(gens)}", dict(graph), flush=True)
        if dfa:
            print(f"DFA n={n}", dict(dfa), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the assertions are enabled.")
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument(
        "--construct",
        action="store_true",
        help="Also test the separate word constructor on the one-point cases.",
    )
    options = args.parse_args()
    codes()
    small(options.construct)
