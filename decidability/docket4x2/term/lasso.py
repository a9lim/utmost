#!/usr/bin/env python3
"""lasso.py: a pumpable cycle in a linear transition graph, which no measure of any kind can rank.

    lasso.py FILE.ltg [--bound B] [--depth D]

Explores the graph's concrete states (node, quantities <= B) from every such state, depth-first
to D edges, looking for a path s -> ... -> s' at the same node with s' >= s in every quantity and
the same edge sequence applying again from s' (checked 6 times). Such a path is an infinite run
of the abstraction, so `utmost ltg` failing on that graph says the abstraction, not the class of
measures, is too coarse. Edges' source arguments are solved when each is `c` or `v + c`.
"""
import re
import sys
from itertools import product

def parse_aff(s):
    s = s.replace(' ', '')
    terms = re.findall(r'[+-]?[^+-]+', s)
    c, a = 0, {}
    for t in terms:
        sign = -1 if t.startswith('-') else 1
        t = t.lstrip('+-')
        m = re.fullmatch(r'(\d*)\*?([A-Za-z_]\w*)', t)
        if m:
            k = int(m.group(1)) if m.group(1) else 1
            a[m.group(2)] = a.get(m.group(2), 0) + sign * k
        else:
            c += sign * int(t)
    return c, a

def parse(path):
    nodes, edges = {}, []
    for line in open(path):
        line = line.split('#')[0].strip()
        if not line:
            continue
        if line.startswith('node '):
            p = line.split()
            nodes[p[1]] = p[2:]
            continue
        lab = None
        if re.match(r'^[\w.-]+:', line):
            lab, line = line.split(':', 1)
        lhs, rhs = [x.strip() for x in line.split('->')]
        def side(x):
            m = re.fullmatch(r'(\w+)\((.*)\)', x)
            if not m:
                return x, []
            return m.group(1), [parse_aff(e) for e in m.group(2).split(',')] if m.group(2).strip() else []
        edges.append((lab or 'e%d' % len(edges), side(lhs), side(rhs)))
    return nodes, edges

def apply(edge, node, vals):
    lab, (sn, sa), (dn, da) = edge
    if sn != node or len(sa) != len(vals):
        return None
    env = {}
    for (c, a), v in zip(sa, vals):
        if not a:
            if c != v:
                return None
        elif len(a) == 1 and list(a.values())[0] == 1:
            x = list(a)[0]
            if v - c < 0 or env.get(x, v - c) != v - c:
                return None
            env[x] = v - c
        else:
            return None
    out = []
    for c, a in da:
        if any(x not in env for x in a):
            return None
        out.append(c + sum(k * env[x] for x, k in a.items()))
    return dn, tuple(out)

def main():
    a = sys.argv[1:]
    path = a.pop(0)
    B, D = 6, 6
    while a:
        x = a.pop(0)
        if x == '--bound':
            B = int(a.pop(0))
        elif x == '--depth':
            D = int(a.pop(0))
    nodes, edges = parse(path)
    found = 0
    for n, qs in nodes.items():
        for vals in product(range(B + 1), repeat=len(qs)):
            start = (n, vals)
            stack = [(start, [])]
            while stack and found < 3:
                (node, v), path_ = stack.pop()
                if path_ and node == n and all(x >= y for x, y in zip(v, vals)):
                    # pump the same sequence
                    s, ok = (node, v), True
                    for _ in range(6):
                        for e in path_:
                            s = apply(e, *s) if s else None
                            if s is None or s[0] in ('Halt', 'Base'):
                                ok = False
                                break
                        if not ok:
                            break
                    if ok:
                        print('%s%s: %s, then %s%s, pumps (6 more rounds end at %s%s)'
                              % (n, vals, ' '.join(e[0] for e in path_), node, v, s[0], s[1]))
                        found += 1
                        break
                if len(path_) >= D:
                    continue
                for e in edges:
                    r = apply(e, node, v)
                    if r and r[0] in nodes:
                        stack.append((r, path_ + [e]))
            if found >= 3:
                return
    if not found:
        print('no pumpable cycle with quantities <= %d and length <= %d' % (B, D))

if __name__ == '__main__':
    main()
