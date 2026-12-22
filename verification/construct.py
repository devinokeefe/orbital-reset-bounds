#!/usr/bin/env python3
"""Construct a reset word by the paper's two pair searches. Python 3.10+.

Input is a sequence of rows. Row a is the map of symbol a on states
0,...,n-1. Output is a tuple of row indices, in left-to-right reading order.
No inverse permutations are added. This implements the labelled one-point
case, not the abstract balanced criterion for arbitrary extra letters.

Run this file without arguments for deterministic examples. With one
argument read a JSON array of rows from that file and print a JSON word.
"""

import json
import sys
from collections import deque
from pathlib import Path


def _permutation(row):
    return len(set(row)) == len(row)


def _tree(table, roots, depth, permutations):
    """Shortest pair distances, with one first witness per root."""
    # Arc data are (length, previous pair, label). Root labels for the
    # first tree remember the singular symbol that produced the seed arc.
    paths = {p: (0, None, a) for p, a in roots.items()}
    active = list(paths)
    for i in range(1, depth + 1):
        fresh = []
        for a, row in enumerate(table):
            if permutations and not _permutation(row):
                continue
            for src in active:
                dest = (row[src[0]], row[src[1]])
                if dest not in paths:
                    paths[dest] = (i, src, a)
                    fresh.append(dest)
        if not fresh:
            break
        active = fresh
    return paths


def _path(tree, predicate, with_root):
    best = None
    size = sys.maxsize
    for (x, y), (length, _, _) in tree.items():
        if length < size and predicate(x, y):
            size = length
            best = (x, y)
    if best is None:
        return None
    letters = []
    while True:
        _, prev, symbol = tree[best]
        if prev is None:
            if with_root:
                letters.append(symbol)
            break
        letters.append(symbol)
        best = prev
    return tuple(reversed(letters))


def _blocks(n, pairs):
    graph = [[] for _ in range(n)]
    for x, y in pairs:
        graph[x].append(y)
        graph[y].append(x)
    part = [-1] * n
    b = 0
    for x in range(n):
        if part[x] >= 0:
            continue
        part[x] = b
        stack = [x]
        while stack:
            for y in graph[stack.pop()]:
                if part[y] == -1:
                    part[y] = b
                    stack.append(y)
        b += 1
    return part, b


def preimage(table, target, word):
    for a in reversed(word):
        target = {i for i, x in enumerate(table[a]) if x in target}
    return target


def image(table, word):
    states = set(range(len(table[0])))
    for a in word:
        states = {table[a][x] for x in states}
    return states


def reset(table):
    """Return a reset word. Raise ValueError outside the specified class."""
    if not table or len(table[0]) < 3:
        raise ValueError("A nonempty table on at least three states is required.")
    n = len(table[0])
    # Validation, transitivity, and seed construction use O(n^2) storage
    # even if the table has many redundant symbols.
    adj = [set() for _ in range(n)]
    seeds = {}
    best_rank = n
    for a, row in enumerate(table):
        if len(row) != n or any(type(x) is not int or x < 0 or x >= n for x in row):
            raise ValueError("Each row must list n images in range(n).")
        counts = [0] * n
        for x in row:
            counts[x] += 1
        multiple = [x for x in range(n) if counts[x] >= 2]
        if not multiple:
            for x, y in enumerate(row):
                adj[x].add(y)
            continue
        if len(multiple) != 1:
            raise ValueError("A singular symbol has several nonsingleton fibres.")
        z = multiple[0]
        for x in range(n):
            if not counts[x]:
                seeds.setdefault((x, z), a)
        r = n - counts[z] + 1
        if r < best_rank:
            best_rank, start, sink = r, a, z
    seen, todo = {0}, deque([0])
    while todo:
        for x in adj[todo.popleft()]:
            if x not in seen:
                seen.add(x)
                todo.append(x)
    # A finite set of permutations generates a group as a monoid.
    if len(seen) < n:
        raise ValueError("The permutation action is not transitive.")
    if not seeds:
        raise ValueError("There is no singular letter.")
    if best_rank == 1:
        return (start,)

    arcs = _tree(table, seeds, n - 2 + n // 2, True)
    part, b = _blocks(n, arcs)
    roots = {(x, y): None for x in range(n) for y in range(x + 1, n) if part[x] == part[y]}
    tests = _tree(table, roots, b - 1, False)
    chunks = [(start,)]
    s = preimage(table, {sink}, (start,))
    while len(s) < n:
        v = _path(tests, lambda x, y, s=s: (x in s) != (y in s), False)
        if v is None:
            raise ValueError("The automaton is not synchronizing.")
        t = preimage(table, s, v)
        u = _path(arcs, lambda x, y, t=t: x not in t and y in t, True)
        if u is None or len(t) != len(s):
            raise ArithmeticError("Invalid intermediate split.")
        large = preimage(table, t, u)
        if len(large) <= len(s):
            raise ArithmeticError("Invalid extension.")
        if len(s) == n - 1 and len(v) + len(u) > best_rank + 1:
            raise ArithmeticError("Last step too long.")
        # New word u v must be prepended, never appended.
        chunks.append(u + v)
        s = large
    return tuple(a for piece in reversed(chunks) for a in piece)


def _test():
    from examples import layer_family
    from stress import best_bound

    def verify(table, rank):
        w = reset(table)
        n = len(table[0])
        if len(image(table, w)) != 1 or len(w) > best_bound(n, rank):
            raise ArithmeticError("Constructed word failed check.")
        return len(w)

    for n in range(3, 61):
        g = tuple((x - 1) % n for x in range(n))
        f = (1,) + (0,) * (n - 1)
        if verify((g, f), 2) != 4:
            raise ArithmeticError("Unexpected rank-two length.")
        cycle = tuple((x + 1) % n for x in range(n))
        defect = tuple(range(n - 1)) + (0,)
        if verify((cycle, defect), n - 1) != (n - 1) ** 2:
            raise ArithmeticError("Unexpected cyclic length.")
        if reset((g, (1,) * n)) != (1,):
            raise ArithmeticError("Expected a constant letter.")
    print("Cyclic, rank-two and constant-letter tests passed for n=3,...,60.")
    for b in range(1, 17):
        verify(layer_family(b), 5 * b - 1)
    print("Five-point layers passed for b=1,...,16.")
    # One permutation orbit. A merger within a parity class can never
    # identify two states of different parity in this example.
    try:
        reset(((1, 2, 3, 0), (2, 1, 2, 3)))
    except ValueError as exc:
        if str(exc) != "The automaton is not synchronizing.":
            raise
    else:
        raise ArithmeticError("Expected a nonsynchronizing example.")
    print("Nonsynchronizing example correctly rejected.")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        _test()
    elif len(sys.argv) == 2:
        print(json.dumps(reset(json.loads(Path(sys.argv[1]).read_text(encoding="utf-8")))))
    else:
        raise SystemExit("usage: python construct.py [table.json]")
