#!/usr/bin/env python3
"""addtc.py SPEC OUT START... : evtc's closed set (sets/SPEC.evtc) plus the translated
cyclers (or cyclers) that the given starts run into (configurations as tr.py reads them,
up to 200,000 steps), with patterns another contains dropped, written to OUT."""
import os
import sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import evtc
from tr import parse_cfg

spec, out = sys.argv[1], sys.argv[2]
tm = evtc.parse(spec)
here = os.path.dirname(os.path.abspath(__file__))
pats = set(l.strip() for l in open(os.path.join(here, 'sets', spec + '.evtc')) if l.strip())
for cfg in sys.argv[3:]:
    q, tape, head = parse_cfg(cfg)
    r = evtc.run(tm, q, tape, head, 200000)
    print(cfg, r[:3] if r[0] != 'tc' else (r[0], r[1], r[3] - r[2]), file=sys.stderr)
    if r[0] in ('tc', 'cyc'):
        pats.update(evtc.patterns(tm, q, tape, head, r))
pats = sorted(pats, key=len)
keep = []
for p in pats:
    if not any(evtc.contains(k, p) for k in keep):
        keep.append(p)
open(out, 'w').write('\n'.join(keep) + '\n')
print(len(keep), 'patterns', file=sys.stderr)
