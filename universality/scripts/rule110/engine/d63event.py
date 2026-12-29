"""What exactly makes R110D63 halt?  Every row of N cells (ending in the
wall cell), run for H rounds: the first round at which the machine halts,
against the first time t at which the CA row ends in k ones (k = 5..7),
and the machine's exactness before it halts."""
import sys
from collections import Counter
import detsearch as D
SPEC = '---1RA2RB_2LE2RA2RC_2RE2RA1RC_0RA1LD2LD_0LF1LF2LD_1LF0RF2LE'
L = {c: i for i, c in enumerate('ABCDEFGH')}
t = []
for part in SPEC.split('_'):
    for k in range(3):
        a = part[3 * k:3 * k + 3]
        t.append(None if a == '...' else 'H' if a == '---' else (int(a[0]), 1 if a[1] == 'R' else -1, L[a[2]]))
S = D.Search(6, 3, [0, 0, 1], [], 60)
N, H = int(sys.argv[1]), int(sys.argv[2])
rel = Counter(); bad = 0
for c in range(1 << (N - 1)):
    row = format((1 << (N - 1)) | c, '0%db' % N)[0:] if False else format(c * 2 + 1, '0%db' % N).lstrip('0')
    rows = D.rows_of(row, H + 2)
    res, x, _ = S.run(t, row, H, rows, None, True)
    if res == 'fail': bad += 1; continue
    hr = x if res == 'halt' else None
    firsts = []
    for k in (5, 6, 7):
        m = (1 << k) - 1
        f = next((tt for tt, r in enumerate(rows) if (int(r, 2) & m) == m and len(r) >= k), None)
        firsts.append(f)
    rel[(hr, firsts[1])] += 1
print('N', N, 'H', H, 'fails', bad)
agree = sum(v for (h, f), v in rel.items() if (h is None and (f is None or f >= H - 1)) or (h is not None and f is not None and h == f + 1))
print('rows where halt round == (first round ending 1^6) + 1, or neither within H:', agree, 'of', sum(rel.values()))
for (h, f), v in sorted(rel.items(), key=lambda kv: -kv[1])[:25]:
    print('  halt', h, 'first 1^6 at', f, v)
