#!/usr/bin/env python3
"""Lists for the (4, 2) run: core tables of the plan, and which to search.

    lists.py core PLAN OUT                 key and spec of the core rows
    lists.py rest CORE TRAIL UNCERT OUT    core specs with no trail term, not known uncertified
    lists.py heavy CERTS LIMIT OUT         specs whose certificate line is longer than LIMIT
"""
import sys
cmd = sys.argv[1]
if cmd == 'core':
    with open(sys.argv[3], 'w') as out:
        for line in open(sys.argv[2]):
            f = line.rstrip('\n').split('\t')
            if len(f) == 5 and f[4] == '-':
                out.write(f'{f[0]}\t{f[3]}\n')
elif cmd == 'rest':
    core = [l.rstrip('\n').split('\t') for l in open(sys.argv[2]) if l.strip()]
    trail = {l.split('\t', 1)[0] for l in open(sys.argv[3]) if l.strip()}
    known = {l.split('\t', 1)[0] for l in open(sys.argv[4]) if l.strip()}
    n = 0
    with open(sys.argv[5], 'w') as out:
        for key, spec in core:
            if spec in trail or key in known:
                continue
            out.write(spec + '\n')
            n += 1
    print(f'{len(core)} core, {len(trail)} with trail, {n} to search', file=sys.stderr)
elif cmd == 'heavy':
    limit = int(sys.argv[3])
    with open(sys.argv[4], 'w') as out:
        for line in open(sys.argv[2]):
            if len(line.rstrip('\n')) > limit:
                out.write(line.split('\t', 1)[0] + '\n')
