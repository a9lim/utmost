"""Read off the queue system a table runs, as a local rule table.

Each record (cmd, q, q2) is one command on raw queue cells. A local rule is
key -> (j, W, V): the first j cells are replaced by W and V is appended,

    q2 = W + q[j:] + V.

Keys are tried from coarse to fine: (cmd, first cell), (cmd, first two
cells), and the same with the parities of the count of every symbol in the
queue (the parity queue needs it). The first key function under which
every key has a consistent (j, W, V) is used. Halts and runaways are keyed
the same way.
"""
from collections import defaultdict


def decomps(q, q2, jmax=2, wmax=2):
    out = []
    n = len(q)
    for j in range(min(jmax, n) + 1):
        for w in range(wmax + 1):
            m = n - j
            if w + m > len(q2):
                continue
            if q2[w: w + m] == q[j:]:
                out.append((j, bytes(q2[:w]), bytes(q2[w + m:])))
    return out


def par(q, syms):
    return tuple(q.count(s) & 1 for s in syms)


def keyfuns(syms):
    return [
        ('c,q0', lambda cmd, q: (cmd, q[:1])),
        ('c,q01', lambda cmd, q: (cmd, q[:2])),
        ('c,q0,par', lambda cmd, q: (cmd, q[:1], par(q, syms))),
        ('c,q01,par', lambda cmd, q: (cmd, q[:2], par(q, syms))),
    ]


def infer(recs, ends, syms):
    """(keyname, rules, halts, runaways) or None if no key function works.

    rules: key -> (j, W, V) (the least j, then the shortest W, of those that
    fit every record); halts: key -> count; runaways: key -> count."""
    for name, kf in keyfuns(syms):
        cand = {}
        ok = True
        for cmd, q, q2 in recs:
            k = kf(cmd, q)
            d = set(decomps(q, q2))
            if k in cand:
                cand[k] &= d
            else:
                cand[k] = d
            if not cand[k]:
                ok = False
                break
        if not ok:
            continue
        rules = {k: min(v, key=lambda x: (x[0], len(x[1]))) for k, v in cand.items()}
        halts, runs = defaultdict(int), defaultdict(int)
        for e in ends:
            if e[0] == 'halt' and e[3] is not None:
                halts[kf(e[3], e[4])] += 1
            elif e[0] == 'runaway' and e[2] is not None:
                runs[kf(e[2], e[3])] += 1
        # a halt key that is also a rule key means the halt is not local in this key
        clash = [k for k in halts if k in rules]
        return name, rules, dict(halts), dict(runs), clash
    return None


def show(res, names):
    if res is None:
        return 'not local'
    name, rules, halts, runs, clash = res
    nm = lambda b: ''.join(names[x] for x in b) if b else '·'
    lines = [f'key {name}']
    for k in sorted(rules, key=lambda k: (k[0], k[1], k[2:] if len(k) > 2 else ())):
        j, W, V = rules[k]
        extra = f' par{k[2]}' if len(k) > 2 else ''
        lines.append(f'  c{k[0]} [{nm(k[1])}]{extra}: drop {j}, front {nm(W)}, append {nm(V)}')
    for k, n in sorted(halts.items(), key=str):
        extra = f' par{k[2]}' if len(k) > 2 else ''
        lines.append(f'  c{k[0]} [{nm(k[1])}]{extra}: HALT x{n}' + (' (clash)' if k in clash else ''))
    for k, n in sorted(runs.items(), key=str):
        extra = f' par{k[2]}' if len(k) > 2 else ''
        lines.append(f'  c{k[0]} [{nm(k[1])}]{extra}: runaway x{n}')
    return '\n'.join(lines)


def canon(res):
    """A hashable form, for grouping tables that run the same system."""
    if res is None:
        return None
    name, rules, halts, runs, clash = res
    return (name, tuple(sorted(rules.items(), key=str)), tuple(sorted(halts, key=str)),
            tuple(sorted(runs, key=str)))
