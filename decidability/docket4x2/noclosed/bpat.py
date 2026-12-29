#!/usr/bin/env python3
"""bpat.py SPEC SEED SKIP STEPS K P BLOCK...: closed-set patterns for a bouncer, by generalizing
the configurations of its orbit. Runs SPEC from SEED (a configuration 'B:01[1]0'), skips SKIP
steps, then writes one pattern per configuration of the next STEPS: each half-tape (in tape order,
blanks beyond stripped) is cut greedily into maximal runs of the BLOCKs (tried in the order
given); a run of r >= K copies becomes U^(K + (r - K) mod P)(U^P)*, shorter runs stay literal.
Patterns are printed once each (src/pattern.rs syntax, blanks beyond both ends)."""
import sys

def parse(spec):
    T = {}
    for q, row in enumerate(spec.split('_')):
        for s in range(len(row) // 3):
            c = row[3 * s:3 * s + 3]
            T[(q, s)] = None if c[0] == '-' else (int(c[0]), -1 if c[1] == 'L' else 1, ord(c[2]) - 65)
    return T

def conf(s):
    q, cells = s.split(':')
    tape = {}; i = 0; head = 0; k = 0
    while k < len(cells):
        if cells[k] == '[':
            head = i; tape[i] = int(cells[k + 1]); i += 1; k += 3
        else:
            tape[i] = int(cells[k]); i += 1; k += 1
    return ord(q) - 65, tape, head

def gen(s, blocks, K, P):
    out = []; i = 0
    while i < len(s):
        best = None
        for u in blocks:
            r = 0
            while s.startswith(u, i + r * len(u)):
                r += 1
            if r >= K and (best is None or r * len(u) > best[1] * len(best[0])):
                best = (u, r)
        if best:
            u, r = best
            lit = K + (r - K) % P
            out.append(u * lit + '(' + u * P + ')*')
            i += r * len(u)
        else:
            out.append(s[i]); i += 1
    return ''.join(out)

def main():
    spec, seed, skip, steps, K, P = sys.argv[1:7]
    blocks = sys.argv[7:]
    skip, steps, K, P = int(skip), int(steps), int(K), int(P)
    T = parse(spec)
    q, tape, h = conf(seed)
    pats = []
    seen = set()
    for t in range(skip + steps):
        if t >= skip:
            nz = [c for c, v in tape.items() if v]
            lo = min(nz + [h]); hi = max(nz + [h])
            L = ''.join(str(tape.get(c, 0)) for c in range(lo, h)).lstrip('0')
            R = ''.join(str(tape.get(c, 0)) for c in range(h + 1, hi + 1)).rstrip('0')
            p = '%s:%s[%d]%s' % ('ABCD'[q], gen(L, blocks, K, P), tape.get(h, 0), gen(R, blocks, K, P))
            if p not in seen:
                seen.add(p); pats.append(p)
        a = T[(q, tape.get(h, 0))]
        if a is None:
            sys.exit('halts at %d' % t)
        w, d, q = a
        tape[h] = w; h += d
    print('\n'.join(pats))

main()
