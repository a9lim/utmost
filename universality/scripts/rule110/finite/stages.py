"""Alternate two kinds of termination stage on a clean-collision SRS.

A stage is a measure that no remaining rule raises in any context and that
some remaining rules lower; those rules can fire only finitely often in any
derivation, so they are removed and the next stage works on the rest.  Two
kinds, alternated until neither removes anything:
  - lex.py's two-body potential (an LP; floating point here, a screen),
  - `utmost srs` matrix interpretations (SAT, checked exactly).
What is left is a relative-termination core: every infinite derivation of
the type-level system eventually uses only those rules.

python3 -I stages.py RULES.trs OUTDIR [utmost-srs-args...]
RULES.trs: one rule a line, `x y -> p q r` (W allowed).
"""
import os
import re
import subprocess
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import lex                    # noqa: E402

UTMOST = os.path.join(HERE, '..', '..', '..', '..', 'target', 'release', 'utmost')


def read(path):
    out = []
    for line in open(path):
        if '->' not in line:
            continue
        l, r = line.split('->')
        x, y = l.split()
        out.append((x, y, tuple(r.split())))
    return out


def write(path, rules):
    with open(path, 'w') as f:
        for x, y, p in rules:
            f.write('%s %s -> %s\n' % (x, y, ' '.join(p)))


def lp_stage(rules):
    lr = [('%s + %s -> %s' % (x, y, ' '.join(p) or '0'), x, y, list(p)) for x, y, p in rules]
    strict, _, _ = lex.level(lr)
    s = set(strict)
    return [r for r, q in zip(rules, lr) if q[0] not in s]


def srs_stage(rules, outdir, k, args):
    path = os.path.join(outdir, 'in%02d.trs' % k)
    write(path, rules)
    res = subprocess.run([UTMOST, 'srs', path] + args, capture_output=True, text=True)
    open(os.path.join(outdir, 'out%02d.txt' % k), 'w').write(res.stdout + res.stderr)
    if 'terminating:' in res.stdout:
        return []
    core = []
    for line in res.stdout.splitlines():
        m = re.match(r'core\s+\d+: (\S+) (\S+) -> ?(.*)$', line)
        if m:
            core.append((m.group(1), m.group(2), tuple(m.group(3).split())))
    if not any(l.startswith('core') for l in res.stdout.splitlines()):
        raise RuntimeError(res.stdout + res.stderr)
    return core


if __name__ == '__main__':
    rules = read(sys.argv[1])
    outdir = sys.argv[2]
    args = sys.argv[3:]
    os.makedirs(outdir, exist_ok=True)
    k = 0
    while rules:
        n0 = len(rules)
        rules = lp_stage(rules)
        print('stage %d (LP two-body): %d -> %d' % (k, n0, len(rules)), flush=True)
        k += 1
        n1 = len(rules)
        if not rules:
            break
        rules = srs_stage(rules, outdir, k, args)
        print('stage %d (matrices): %d -> %d' % (k, n1, len(rules)), flush=True)
        k += 1
        if len(rules) == n0:
            break
    write(os.path.join(outdir, 'core.trs'), rules)
    print('core: %d rules' % len(rules))
