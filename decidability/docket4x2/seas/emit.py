#!/usr/bin/env python3
"""Print the exempt-rank certificate of one of the seas lane's holes, as Lean.

    python3 decidability/docket4x2/seas/emit.py NAME [--check]

Runs `utmost rank SPEC --sweep --exempt ... [--closed P ...] --lean machine` with the flags
below (the closed set's patterns from the file named, one a line; with a side variant,
`UTMOST_RANK_SIDES` set to `../bdom.py sides VARIANT`) and prints the output: the
machine, its closed set, the exempt classes, the rank and `machine_decided_of_exempt`, which
`lean/Decidability/M4N2/Seas/<NAME>.lean` holds unchanged above its hand proof of the
hypothesis (`decidability/targets/4x2-seas.md`). With `--check`, compares the output with the
module instead. The search is deterministic.
"""
import os, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(HERE)))
# name: (machine, exempt patterns, closed-set pattern file in this directory or None for the
# learnt set[, bdom.py side variant])
HOLES = {
    'S1': ('---0LB_1LC0LC_1RD0LA_1RB0RB', ['ABCD:[0].*'], 'S1-closed.txt'),
    'S2': ('1LB---_0RC0LD_1RB1RA_0LB0LC', ['B:[0](00)*1.*', 'A:.*101[0]'], 'S2-closed.txt',
           'b1.1.3.f'),
    'S4': ('0LB---_1LC1LB_1RD1LA_1RB0RD', ['B:.*01[0]'],
           '../noclosed/0LB---_1LC1LB_1RD1LA_1RB0RD.txt'),
    'S3': ('---1LB_1RC1LC_0LA1RD_1RB0RB', ['B:.*10111[0]'],
           '../noclosed/---1LB_1RC1LC_0LA1RD_1RB0RB.txt', 'b1.1.2.f'),
}

def utmost():
    p = os.path.join(ROOT, 'target', 'release', 'utmost')
    return p if os.path.exists(p) else 'utmost'

def emit(name):
    spec, exempt, closed = HOLES[name][:3]
    env = dict(os.environ)
    if len(HOLES[name]) > 3:
        sides = subprocess.run(['python3', os.path.join(HERE, '..', 'bdom.py'), 'sides',
                                HOLES[name][3]], capture_output=True, text=True, check=True).stdout
        f = tempfile.NamedTemporaryFile('w', suffix='.txt', delete=False)
        f.write(sides)
        f.close()
        env['UTMOST_RANK_SIDES'] = f.name
    flags = []
    for e in exempt:
        flags += ['--exempt', e]
    if closed:
        for line in open(os.path.join(HERE, closed)):
            if line.strip():
                flags += ['--closed', line.strip()]
    cmd = [utmost(), 'rank', spec, '--sweep'] + flags + ['--time-limit', '120', '--lean', 'machine']
    out = subprocess.run(cmd, capture_output=True, text=True, cwd=ROOT, env=env)
    if 'UTMOST_RANK_SIDES' in env and env.get('UTMOST_RANK_SIDES') != os.environ.get('UTMOST_RANK_SIDES'):
        os.unlink(env['UTMOST_RANK_SIDES'])
    if out.returncode != 0 or 'theorem machine_decided_of_exempt' not in out.stdout:
        sys.stderr.write(out.stderr)
        raise SystemExit('%s: no certificate' % name)
    return out.stdout

if __name__ == '__main__':
    name = sys.argv[1]
    text = emit(name)
    if '--check' in sys.argv[2:]:
        mod = open(os.path.join(ROOT, 'lean', 'Decidability', 'M4N2', 'Seas', name + '.lean')).read()
        print('match' if text.strip() in mod else 'DIFFERS')
    else:
        sys.stdout.write(text)
