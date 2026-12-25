#!/usr/bin/env python3
"""Case tree for the (2,3) class: which general argument covers which machine.

    utmost enum 2 3 --list > all23.txt
    cc -O2 -o crossing crossing.c
    python3 cases.py all23.txt [--crossing ./crossing] [--max-radius 4]
                     [--residue FILE] [--check]

Reads one orbit representative per line (every machine with a halting
transition), sends each to the first case of `2x3-structure.md` whose test it
passes, and prints the counts. All tests but the window test read the
transition table only. The window test (case C7) is `crossing.c`; without
`--crossing` the script falls back to its own slow copy of it.

`--check` compares the two copies of the window test at radius 1 on every
machine that reaches it, and at radius 2 on a sample.
"""

import argparse
import collections
import random
import subprocess
import sys

STATES = (0, 1)
SYMBOLS = (0, 1, 2)


def parse(spec):
    """'1LA0RA1LB_2RA0RB---' -> {(q, s): None | (write, dir, next)}."""
    table = {}
    for q, row in enumerate(spec.strip().split("_")):
        for s in SYMBOLS:
            c = row[3 * s : 3 * s + 3]
            table[(q, s)] = None if c == "---" else (int(c[0]), c[1], ord(c[2]) - 65)
    return table


def fmt(table):
    def cell(v):
        return "---" if v is None else f"{v[0]}{v[1]}{'AB'[v[2]]}"

    return "_".join("".join(cell(table[(q, s)]) for s in SYMBOLS) for q in STATES)


def orbit(spec):
    """The images of a machine under state swap, symbol swap 1<->2, reflection."""
    t = parse(spec)
    out = set()
    for sw in (0, 1):
        for sy in ({0: 0, 1: 1, 2: 2}, {0: 0, 1: 2, 2: 1}):
            for fl in (False, True):
                u = {}
                for (q, s), v in t.items():
                    if v is not None:
                        w, d, p = v
                        if fl:
                            d = "R" if d == "L" else "L"
                        v = (sy[w], d, p ^ sw)
                    u[(q ^ sw, sy[s])] = v
                out.add(fmt(u))
    return out


def moves(t):
    return [(k, v) for k, v in t.items() if v is not None]


def opp(d):
    return "R" if d == "L" else "L"


def targets(t, d):
    """States some instruction moving in direction d leads to."""
    return {v[2] for _, v in moves(t) if v[1] == d}


def sources(t, d):
    """States that have an instruction moving in direction d."""
    return {k[0] for k, v in moves(t) if v[1] == d}


def written(t, d):
    """Symbols written by instructions moving in direction d."""
    return {v[0] for _, v in moves(t) if v[1] == d}


# C1: never two steps in a row in direction d (Utmost.Frontier.NoTwoLeft and
# its mirror image).
def no_two(t, d):
    return not (targets(t, d) & sources(t, d))


def one_way(t):
    return not sources(t, "L") or not sources(t, "R")


# C2: one state cannot reach the other.
def strongly_connected(t):
    def reach(a, b):
        return any(k[0] == a and v[2] == b for k, v in moves(t))

    return reach(0, 1) and reach(1, 0)


# C3: the one-cell test. Instruction e can be followed at the same cell by e'
# when e' reads what e wrote and the state of e' is one that a move back
# toward the cell can lead to. The test for direction d passes when no cycle
# of this graph contains an instruction moving in direction d.
def cell_test(t, d):
    ins = moves(t)

    def succ(e):
        (_, _), (w, dd, _) = e
        back = targets(t, opp(dd))
        return [f for f in ins if f[0][1] == w and f[0][0] in back]

    for e in ins:
        if e[1][1] != d:
            continue
        seen, stack = set(), succ(e)
        while stack:
            x = stack.pop()
            if x in seen:
                continue
            seen.add(x)
            stack.extend(succ(x))
        if e in seen:
            return False
    return True


# C4: first-visit turns. No instruction moving in direction d is in a state
# that a move the other way leads to and reads a symbol that an instruction
# moving in direction d writes, or the blank.
def first_visit_test(t, d):
    wd = written(t, d) | {0}
    arrive = targets(t, opp(d))
    return not any(v[1] == d and k[0] in arrive and k[1] in wd for k, v in moves(t))


# C5: absorbing seas. State q is absorbed in direction d when, entering blank
# tape in direction d, it never turns round.
def absorbed(t, q, d):
    seen = set()
    while True:
        v = t[(q, 0)]
        if v is None:
            return True
        if v[1] != d:
            return False
        if q in seen:
            return True
        seen.add(q)
        q = v[2]


def sea_absorbing(t, d):
    return all(absorbed(t, q, d) for q in targets(t, d))


# C6: the direction of a move decides the state it leads to.
def direction_decides(t):
    return len(targets(t, "L")) == 1 and len(targets(t, "R")) == 1


# C7: the window test, a slow copy of crossing.c for cross-checking.
def window_test(t, k):
    width = 2 * k
    tgt = {"L": sorted(targets(t, "L")), "R": sorted(targets(t, "R"))}
    index, low, comp, on, stack = {}, {}, {}, set(), []
    edges_of = {}
    counter = [0]
    ncomp = [0]

    def edges(node):
        if node in edges_of:
            return edges_of[node]
        u, p, q = node
        v = t[(q, u[p])]
        out = []
        if v is not None:
            w, d, q2 = v
            u2 = u[:p] + (w,) + u[p + 1 :]
            p2 = p + (1 if d == "R" else -1)
            if 0 <= p2 < width:
                flag = 1 if (p == k and p2 == k - 1) else 2 if (p == k - 1 and p2 == k) else 0
                out.append(((u2, p2, q2), flag))
            elif p2 < 0:
                out.extend(((u2, 0, r), 4) for r in tgt["R"])
            else:
                out.extend(((u2, width - 1, r), 4) for r in tgt["L"])
        edges_of[node] = out
        return out

    def all_nodes():
        def contents(n):
            if n == 0:
                yield ()
                return
            for rest in contents(n - 1):
                for s in SYMBOLS:
                    yield rest + (s,)

        for u in contents(width):
            for p in range(width):
                for q in STATES:
                    yield (u, p, q)

    for root in all_nodes():
        if root in index:
            continue
        index[root] = low[root] = counter[0]
        counter[0] += 1
        stack.append(root)
        on.add(root)
        work = [(root, 0)]
        while work:
            node, i = work[-1]
            es = edges(node)
            if i < len(es):
                work[-1] = (node, i + 1)
                nxt = es[i][0]
                if nxt not in index:
                    index[nxt] = low[nxt] = counter[0]
                    counter[0] += 1
                    stack.append(nxt)
                    on.add(nxt)
                    work.append((nxt, 0))
                elif nxt in on:
                    low[node] = min(low[node], index[nxt])
            else:
                if low[node] == index[node]:
                    while True:
                        x = stack.pop()
                        on.discard(x)
                        comp[x] = ncomp[0]
                        if x == node:
                            break
                    ncomp[0] += 1
                work.pop()
                if work:
                    parent = work[-1][0]
                    low[parent] = min(low[parent], low[node])
    flags = collections.Counter()
    for node, es in edges_of.items():
        for nxt, flag in es:
            if comp[node] == comp[nxt]:
                flags[comp[node]] |= flag
    bad_left = any(f & 5 == 5 for f in flags.values())
    bad_right = any(f & 6 == 6 for f in flags.values())
    return (not bad_left, not bad_right)


def run_crossing(binary, k, specs):
    if not specs:
        return {}
    res = subprocess.run(
        [binary, str(k)], input="\n".join(specs) + "\n", capture_output=True, text=True, check=True
    )
    out = {}
    for line in res.stdout.splitlines():
        spec, left, right = line.split()
        out[spec] = (left == "1", right == "1")
    return out


def table_case(t):
    """The first table-level case a machine falls in, or None."""
    if no_two(t, "L") or no_two(t, "R"):
        return "C1"
    if not strongly_connected(t):
        return "C2"
    if cell_test(t, "L") or cell_test(t, "R"):
        return "C3"
    if first_visit_test(t, "L") or first_visit_test(t, "R"):
        return "C4"
    if sea_absorbing(t, "L") and sea_absorbing(t, "R"):
        return "C5"
    if direction_decides(t):
        return "C6"
    return None


# The six machines the survey left open at 4,000 steps and span 8, and a
# seventh exponential one found while writing the case tree.
SLOW = [
    "1LA0RA1LB_2RA0RB---",
    "---0LA1RB_2RB1LA0LB",
    "1LB---2RA_1RA2LB1RB",
    "1LA1RB---_1LB2LA0RB",
    "1LA---2RB_1LB2LA0RB",
    "1LA0RB1LB_2RA0RA---",
    "0LA1RB1RA_2LA---0RB",
]


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    ap.add_argument("machines")
    ap.add_argument("--crossing", help="path to the compiled crossing.c")
    ap.add_argument("--max-radius", type=int, default=4)
    ap.add_argument("--residue", help="write the machines no case covers to this file")
    ap.add_argument("--check", action="store_true", help="cross-check the two window tests")
    args = ap.parse_args()

    specs = [line.strip() for line in open(args.machines) if line.strip()]
    case = {}
    counts = collections.Counter()
    one_way_count = 0
    rest = []
    for spec in specs:
        t = parse(spec)
        c = table_case(t)
        if c is None:
            rest.append(spec)
        else:
            case[spec] = c
            counts[c] += 1
            if c == "C1" and one_way(t):
                one_way_count += 1

    def window(k, batch):
        if args.crossing:
            return run_crossing(args.crossing, k, batch)
        return {s: window_test(parse(s), k) for s in batch}

    by_radius = {}
    for k in range(1, args.max_radius + 1):
        res = window(k, rest)
        if args.check and args.crossing:
            sample = rest if k == 1 else random.Random(k).sample(rest, min(200, len(rest)))
            if k <= 2:
                bad = [s for s in sample if window_test(parse(s), k) != res[s]]
                print(f"check: radius {k}, {len(sample)} machines, {len(bad)} disagreements")
        passed = [s for s in rest if res[s][0] or res[s][1]]
        by_radius[k] = len(passed)
        for s in passed:
            case[s] = f"C7.{k}"
        rest = [s for s in rest if not (res[s][0] or res[s][1])]

    total = len(specs)
    print(f"machines with a halting transition: {total}")
    print(f"C1 never two steps the same way in a row      {counts['C1']:7d}   (one-way: {one_way_count})")
    print(f"C2 one state cannot reach the other           {counts['C2']:7d}")
    core = total - counts["C1"] - counts["C2"]
    print(f"   core                                       {core:7d}")
    print(f"C3 one-cell test                              {counts['C3']:7d}")
    print(f"C4 first-visit turns                          {counts['C4']:7d}")
    print(f"C5 both seas absorbing                        {counts['C5']:7d}")
    print(f"C6 direction decides the state                {counts['C6']:7d}")
    for k, v in by_radius.items():
        print(f"C7 window test, radius {k}                      {v:7d}")
    print(f"C8 residue                                    {len(rest):7d}")

    # How much of C2 the core tests would cover on their own.
    c2 = [s for s in specs if case.get(s) == "C2"]
    also = 0
    left = []
    for s in c2:
        t = parse(s)
        if (
            cell_test(t, "L")
            or cell_test(t, "R")
            or first_visit_test(t, "L")
            or first_visit_test(t, "R")
            or (sea_absorbing(t, "L") and sea_absorbing(t, "R"))
            or direction_decides(t)
        ):
            also += 1
        else:
            left.append(s)
    for k in range(1, args.max_radius + 1):
        res = window(k, left)
        also += sum(1 for s in left if res[s][0] or res[s][1])
        left = [s for s in left if not (res[s][0] or res[s][1])]
    print(f"C2 machines that also pass one of C3 to C7: {also} of {len(c2)}")

    known = set(specs)
    residue = set(rest)
    for spec in SLOW:
        rep = sorted(orbit(spec) & known)
        where = "residue" if rep and rep[0] in residue else case.get(rep[0], "?") if rep else "not found"
        print(f"slow {spec}: representative {rep[0] if rep else '-'}: {where}")

    if args.residue:
        with open(args.residue, "w") as f:
            for s in rest:
                f.write(s + "\n")


if __name__ == "__main__":
    main()
