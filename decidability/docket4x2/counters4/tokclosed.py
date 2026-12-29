#!/usr/bin/env python3
"""tokclosed.py SPEC CLOSED KL EL GL KR ER GR [SECONDS] [--lean]: `../tokens.py`'s token side
automata (the last K runs/gaps of each half-tape; the nearest E by class, older by parity, gaps G
or more tokens away forgotten, '-' for never) with a closed set given as patterns, through
`utmost rank --sweep` on one thread (deterministic). Prints the result line, or with --lean the
emitted Lean."""
import os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..'))
import tokens as TK

def main():
    a = [x for x in sys.argv[1:] if x != '--lean']
    lean = '--lean' in sys.argv
    spec, closed = a[0], a[1]
    p = [None if x == '-' else int(x) for x in a[2:8]]
    secs = a[8] if len(a) > 8 else '300'
    dl = TK.automaton(p[0], p[1], p[2]); dr = TK.automaton(p[3], p[4], p[5])
    with tempfile.TemporaryDirectory() as tmp:
        sides = os.path.join(tmp, 'sides.txt')
        line = '%d\t%d\t%s\t%s\n' % (len(dl) // 2, len(dr) // 2, ','.join(map(str, dl)), ','.join(map(str, dr)))
        open(sides, 'w').write(line)
        args = [TK.U, 'rank', spec, '--sweep', '--threads', '1', '--time-limit', secs, '--closed', '@' + closed]
        if lean: args += ['--lean', 'machine']
        r = subprocess.run(args, env=dict(os.environ, UTMOST_RANK_SIDES=sides), capture_output=True, text=True)
    if lean:
        if r.returncode: sys.exit('no rank')
        sys.stdout.write(r.stdout); return
    last = [l for l in (r.stdout + r.stderr).splitlines() if 'rank found' in l or 'NO RANK' in l or 'left with' in l or 'time limit' in l]
    print('%d x %d token states: %s' % (len(dl) // 2, len(dr) // 2, ' | '.join(last[-2:])))
    print('sides', line.strip().replace('\t', ' '))

if __name__ == '__main__':
    main()
