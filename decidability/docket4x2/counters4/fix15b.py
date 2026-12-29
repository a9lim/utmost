"""fix15.py BASE ADD OUT W0 [ROUNDS]: grow ADD (counter-family patterns Q:LEFT[s]RIGHT.* whose
last explicit cell is the engine end E) until BASE + ADD passes a randomized one-step closure
check; each escaping successor is abstracted as in gen15.py (left: 1(00|01)* plus the last >= W0
cells, pairs parsed only up to E-7; right exact to E, runs of 01/10 left of E-6 compressed)."""
import os, sys, random, re
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'counters3'))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import audit
from closecheck import parse_re, sample
spec = '0LB---_1RC0LC_0RD0LA_1LA0RC'
T = audit.parse(spec)
base, add, out, W0 = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
rounds = int(sys.argv[5]) if len(sys.argv) > 5 else 30
PRE = len(sys.argv) > 6 and sys.argv[6] == 'pre'
def comp(s):
    s = re.sub(r'(?:01){3,}', '0101(01)*', s)
    return s
def comp10(s):
    # compress 10-runs only outside already-compressed groups
    parts = re.split(r'(0101\(01\)\*)', s)
    return ''.join(p if p.startswith('0101(') else re.sub(r'(?:10){3,}', '1010(10)*', p) for p in parts)
def abstract(q, tape, p, E):
    ones = [i for i in range(len(tape)) if tape[i]]
    H = ones[0]
    pre = ''
    if PRE and H + 1 < len(tape) and tape[H + 1] == 1 and p > H + 1:
        H += 1; pre = '1'
    if p <= H:
        Ls = ''
    else:
        L = ''.join(str(x) for x in tape[H:p])
        j = 0
        lim = min(len(L) - W0, (E - 6) - H)
        while 1 + 2 * (j + 1) <= lim and L[1 + 2 * j] == '0':
            j += 1
        X = L[1 + 2 * j:]
        if len(X) > 14:
            return None
        Ls = pre + '1(00|01)*' + X
    cut = max(0, (E - 6) - (p + 1))
    R = ''.join(str(x) for x in tape[p + 1:E + 1])
    R = comp10(comp(R[:cut])) + R[cut:]
    return '%s:%s[%d]%s.*' % ('ABCD'[q], Ls, tape[p], R)
addp = [l.strip() for l in open(add) if l.strip() and not l.startswith('#')]
basep = [l.strip() for l in open(base) if l.strip() and not l.startswith('#')]
rng = random.Random(7)
for rd in range(rounds):
    allp = basep + addp
    open(out, 'w').write('\n'.join(allp) + '\n')
    pats = audit.load(out)
    new = {}
    bad = 0
    for line in allp:
        st, rest = line.split(':', 1)
        i = rest.index('['); j = rest.index(']')
        lre, hs, rre = rest[:i], rest[i + 1:j], rest[j + 1:]
        counter = rre.endswith('.*') and not lre.startswith('.*')
        L = parse_re(lre); R = parse_re(rre[:-2] if counter else rre)
        for _ in range(150):
            q = 'ABCD'.index(rng.choice(st))
            l = sample(L, rng); r = sample(R, rng); h = rng.choice('01' if hs == '.' else hs)
            inert = ''.join(rng.choice('01') for _ in range(4)) if counter else ''
            pad = 8
            cells = [0] * pad + [int(c) for c in l] + [int(h)] + [int(c) for c in r]
            E = len(cells) - 1
            tape = cells + [int(c) for c in inert] + [0] * pad
            pos = pad + len(l)
            a = T[q, tape[pos]]
            if a is None:
                print('HALT from', line, audit.show(q, tape, pos)); bad += 1; continue
            w, d, q2 = a
            tape[pos] = w; pos += d
            if not audit.member(pats, q2, tape, pos):
                if not counter or pos > E:
                    print('ESCAPE (not counter) from', line, audit.show(q2, tape, pos)); bad += 1; continue
                ab = abstract(q2, tape, pos, E)
                if ab is None:
                    print('NO ABSTRACTION from', line, audit.show(q2, tape, pos)); bad += 1; continue
                new.setdefault(ab, line)
    print('round', rd, 'patterns', len(allp), 'new', len(new), 'bad', bad, flush=True)
    if not new or bad:
        for k, v in list(new.items())[:10]: print('  ', k, '<-', v)
        break
    addp += list(new)
open(add + '.grown', 'w').write('\n'.join(addp) + '\n')
