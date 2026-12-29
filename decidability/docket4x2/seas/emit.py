#!/usr/bin/env python3
"""Write the exempt-rank certificates of the seas lane's holes as Lean modules.

    python3 decidability/docket4x2/seas/emit.py [NAME ...]

For each hole (all four by default) this runs `utmost rank SPEC --sweep --exempt ... --lean
machine` with the flags below and writes `lean/Generated/Seas/<NAME>Cert.lean`, namespace
`Generated.Seas.<NAME>`: the machine, its closed set, the exempt classes, the rank and the
theorem `machine_decided_of_exempt`, whose hypothesis `hE` the hand proof in
`lean/Decidability/M4N2/Seas/<NAME>.lean` supplies (`decidability/targets/4x2-seas.md`).
The search is deterministic, so the modules come out the same each time.
"""
import os, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
HERE = os.path.dirname(os.path.abspath(__file__))
# name: (machine, exempt patterns, closed-set pattern file in this directory or None for the
# learnt set, side automata or None)
HOLES = {
    'S1': ('---0LB_1LC0LC_1RD0LA_1RB0RB', ['ABCD:[0].*'], 'S1-closed.txt', None),
}

def utmost():
    for p in (os.path.join(ROOT, 'target', 'release', 'utmost'),):
        if os.path.exists(p):
            return p
    return 'utmost'

def emit(name):
    spec, exempt, closed, sides = HOLES[name]
    env = dict(os.environ)
    flags = []
    for e in exempt:
        flags += ['--exempt', e]
    if closed:
        for line in open(os.path.join(HERE, closed)):
            if line.strip():
                flags += ['--closed', line.strip()]
    cmd = [utmost(), 'rank', spec, '--sweep'] + flags + ['--time-limit', '120', '--lean', 'machine']
    out = subprocess.run(cmd, capture_output=True, text=True, env=env, cwd=ROOT)
    if out.returncode != 0 or 'theorem machine_decided_of_exempt' not in out.stdout:
        sys.stderr.write(out.stderr)
        raise SystemExit('%s: no certificate' % name)
    d = os.path.join(ROOT, 'lean', 'Generated', 'Seas')
    os.makedirs(d, exist_ok=True)
    path = os.path.join(d, name + 'Cert.lean')
    with open(path, 'w') as f:
        f.write('import Utmost.Exempt\n\n')
        how = ' '.join("--exempt '%s'" % e for e in exempt)
        if closed:
            how += " --closed P for each line P of decidability/docket4x2/seas/%s" % closed
        f.write('/-! The exempt-rank certificate of the seas lane\'s hole %s, `%s`: the output of\n'
                '`utmost rank %s --sweep %s --lean machine`,\n'
                'written by `decidability/docket4x2/seas/emit.py`. -/\n\n' % (name, spec, spec, how))
        f.write('namespace Generated.Seas.%s\n\n' % name)
        f.write(out.stdout.rstrip() + '\n\n')
        f.write('end Generated.Seas.%s\n' % name)
    print(path, out.stderr.strip().splitlines()[-1])

if __name__ == '__main__':
    for name in (sys.argv[1:] or sorted(HOLES)):
        emit(name)
