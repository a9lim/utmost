#!/usr/bin/env python3
"""narrow.py: the narrowest frontier exemption under which an hE hole still ranks.

    narrow.py BASE OUTDIR PROCS [LIMIT]      narrow every machine of BASE (base.tsv lines)
    narrow.py one MACHINE PATTERN...         one try, printed (closed set and sides as BASE says)
    narrow.py regrow RESULT BASE OUTDIR PROCS [LIMIT]   grow every pattern of RESULT's exemptions
                                             again, in turn, until none grows

BASE lines: machine, group, modes (right,left,both as they rank in the source TSV), closed-set
info (`evtc`, or `closed=learnt|docket4x2/noclosed|<file> sides=learnt|<bdom variant>
search=sweep|plain`), held-by. The closed set is evtc's (`../evtc.py`, seed 1, regenerated
into OUTDIR/closed/), the noclosed lane's pattern file, or `utmost rank`'s own learnt one,
with `bdom.py sides VARIANT` through UTMOST_RANK_SIDES where the source used them.

Per machine, starting from the frontier exemption it ranks with (right `ABCD:.*[0]`, left
`ABCD:[0].*`, or both), each side in turn:

1. states: a single state if one ranks alone; otherwise drop states one at a time from those
   that step onto that frontier (targets of R moves on the right, L moves on the left);
2. context: per remaining state, one more cell next to the head (the cell further from the
   head prepended on the right, appended on the left) while one of `0`/`1` alone still ranks.

Each try is `utmost rank --sweep` (or plain) with LIMIT seconds (default 30). OUTDIR/log.tsv
gets one line a try (machine, patterns, OK/NO, levels, seconds, left, exempt classes, audit);
OUTDIR/result.tsv one line a machine with the narrowest exemption found.
4x2-narrow.md.
"""
import os
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor, as_completed

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
U = os.environ.get('UTMOST', os.path.join(ROOT, 'target', 'release', 'utmost'))
EVTC = os.path.join(HERE, '..', 'evtc.py')
BDOM = os.path.join(HERE, '..', 'bdom.py')
LIMIT = 30


def targets(m):
    """States entered by right moves and by left moves."""
    R, L = set(), set()
    for q, p in enumerate(m.split('_')):
        for x in range(2):
            t = p[3 * x:3 * x + 3]
            if t[0] == '-' or t[2] == 'Z':
                continue
            (R if t[1] == 'R' else L).add(t[2])
    return ''.join(sorted(R)), ''.join(sorted(L))


class Entry:
    """One exempt pattern: states, left word, head symbols, right word, free far ends."""

    def __init__(self, st, lw='', h='0', rw='', lf=True, rf=False):
        self.st, self.lw, self.h, self.rw, self.lf, self.rf = st, lw, h, rw, lf, rf

    def pat(self):
        return '%s:%s%s[%s]%s%s' % (self.st, '.*' if self.lf else '', self.lw, self.h, self.rw,
                                     '.*' if self.rf else '')

    def copy(self, **kw):
        d = dict(st=self.st, lw=self.lw, h=self.h, rw=self.rw, lf=self.lf, rf=self.rf)
        d.update(kw)
        return Entry(**d)

    def grow(self):
        """The two ways to add a cell of context away from the head."""
        out = []
        if self.lf:
            out += [self.copy(lw=c + self.lw) for c in '01']
        if self.rf:
            out += [self.copy(rw=self.rw + c) for c in '01']
        return out


def setup(info, outdir, m):
    """(args, env) for this machine's closed set and sides."""
    args, env = [], dict(os.environ)
    kv = dict(x.split('=', 1) for x in info.split() if '=' in x)
    search = kv.get('search', 'sweep')
    if info.startswith('evtc') or info.startswith('file='):
        if info.startswith('file='):
            path = kv['file'] if os.path.isabs(kv['file']) else os.path.join(ROOT, kv['file'])
        else:
            path = os.path.join(outdir, 'closed', m + '.txt')
            if not os.path.exists(path):
                os.makedirs(os.path.dirname(path), exist_ok=True)
                txt = subprocess.run([sys.executable, EVTC, m], capture_output=True, text=True).stdout
                open(path, 'w').write(txt)
        args += ['--closed', '@' + path]
    else:
        c = kv.get('closed', 'learnt')
        if c == 'docket4x2/noclosed':
            args += ['--closed', '@' + os.path.join(ROOT, 'decidability', 'docket4x2', 'noclosed', m + '.txt')]
        elif c.startswith('learnt'):
            pass
        else:
            args += ['--closed', '@' + (c if os.path.isabs(c) else os.path.join(ROOT, c))]
        s = kv.get('sides', 'learnt')
        if s != 'learnt':
            sp = os.path.join(outdir, 'sides', s + '.txt')
            if not os.path.exists(sp):
                os.makedirs(os.path.dirname(sp), exist_ok=True)
                txt = subprocess.run([sys.executable, BDOM, 'sides', s], capture_output=True, text=True).stdout
                open(sp, 'w').write(txt)
            env['UTMOST_RANK_SIDES'] = sp
    if search == 'sweep':
        args.append('--sweep')
    return args, env


def attempt(m, setup_, pats, limit, log):
    args, env = setup_
    cmd = ['nice', '-n', '12', U, 'rank', m, '--threads', '1', '--time-limit', str(limit)] + args
    for p in pats:
        cmd += ['--exempt', p]
    t0 = time.time()
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=limit * 3 + 30, env=env)
        text = r.stdout + r.stderr
    except subprocess.TimeoutExpired:
        text = 'timeout'
    secs = time.time() - t0
    ok = 'rank found and checked' in text
    lv = re.search(r'rank found and checked: (\d+) levels', text)
    left = re.search(r'(\d+) class transitions are left', text)
    ex = re.search(r'exempt: .* \((\d+) classes\); (.*)', text)
    stray = re.search(r'(\S+) is exempted and neither halts', text)
    rec = dict(ok=ok, levels=int(lv.group(1)) if lv else None, secs=secs,
               left=left.group(1) if left else ('stray' if stray else ('timeout' if text == 'timeout' else '?')),
               classes=ex.group(1) if ex else '-', audit=ex.group(2) if ex else (stray.group(0) if stray else ''))
    log.write('%s\t%s\t%s\t%s\t%.1f\t%s\t%s\t%s\n' % (m, ' '.join(pats), 'OK' if ok else 'NO', rec['levels'],
                                                   secs, rec['left'], rec['classes'], rec['audit']))
    log.flush()
    return rec


def narrow(m, info, modes, outdir, limit, log):
    su = setup(info, outdir, m)
    Rt, Lt = targets(m)
    if modes.startswith('wall'):  # 'wall:PATTERN' for an interior wall exemption
        sides = {'wall': [Entry('ABCD', lw='0', h='0', lf=True, rf=True)]}
        order = ['wall']
        tgt = {'wall': 'ABCD'}
    else:
        ms = modes.split(',')
        if 'right' in ms:
            order = ['right']
        elif 'left' in ms:
            order = ['left']
        else:
            order = ['right', 'left']
        sides = {'right': [Entry('ABCD', lf=True, rf=False)], 'left': [Entry('ABCD', lf=False, rf=True)]}
        sides = {k: v for k, v in sides.items() if k in order}
        tgt = {'right': Rt, 'left': Lt}

    def pats(sd):
        return [e.pat() for k in order for e in sd[k]]

    base = attempt(m, su, pats(sides), limit, log)
    if not base['ok']:
        return dict(m=m, ok=False, pats=pats(sides), rec=base)
    best = base
    for k in order:
        # 1. states
        single = []
        for x in tgt[k]:
            trial = dict(sides)
            trial[k] = [sides[k][0].copy(st=x)]
            r = attempt(m, su, pats(trial), limit, log)
            if r['ok']:
                single.append((r['levels'], x, r))
        if single:
            single.sort()
            _, x, r = single[0]
            sides = dict(sides)
            sides[k] = [sides[k][0].copy(st=x)]
            best = r
        else:
            st = tgt[k]
            trial = dict(sides)
            trial[k] = [sides[k][0].copy(st=st)]
            r = attempt(m, su, pats(trial), limit, log)
            if r['ok']:
                sides, best = trial, r
                for x in list(st):
                    if len(st) == 1:
                        break
                    s2 = st.replace(x, '')
                    trial = dict(sides)
                    trial[k] = [sides[k][0].copy(st=s2)]
                    r = attempt(m, su, pats(trial), limit, log)
                    if r['ok']:
                        st, sides, best = s2, trial, r
            # split into one entry per state, so context can differ by state
            st = sides[k][0].st
            if len(st) > 1:
                trial = dict(sides)
                trial[k] = [sides[k][0].copy(st=x) for x in st]
                sides = trial
        # 2. context, per entry
        for i in range(len(sides[k])):
            for depth in range(5):
                grown = None
                for g in sides[k][i].grow():
                    trial = dict(sides)
                    trial[k] = list(sides[k])
                    trial[k][i] = g
                    r = attempt(m, su, pats(trial), limit, log)
                    if r['ok']:
                        grown = (trial, r)
                        break
                if not grown:
                    break
                sides, best = grown
    return dict(m=m, ok=True, pats=pats(sides), rec=best, base=base)


def entry_of(p):
    st, rest = p.split(':', 1)
    i, j = rest.index('['), rest.index(']')
    l, h, r = rest[:i], rest[i + 1:j], rest[j + 1:]
    lf, rf = l.startswith('.*'), r.endswith('.*')
    return Entry(st, lw=l[2:] if lf else l, h=h, rw=r[:-2] if rf else r, lf=lf, rf=rf)


def regrow(m, info, pats, outdir, limit, log, rounds=3):
    """Grow the context of each pattern of a ranked exemption again, in turn, until no pattern
    grows: a pattern narrowed early can often grow further once the others are narrow."""
    su = setup(info, outdir, m)
    es = [entry_of(p) for p in pats]
    best = attempt(m, su, [e.pat() for e in es], limit, log)
    if not best['ok']:
        return dict(m=m, ok=False, pats=pats, rec=best)
    for _ in range(rounds):
        changed = False
        for i in range(len(es)):
            for depth in range(6):
                grown = None
                for g in es[i].grow():
                    trial = list(es)
                    trial[i] = g
                    r = attempt(m, su, [e.pat() for e in trial], limit, log)
                    if r['ok']:
                        grown = (trial, r)
                        break
                if not grown:
                    break
                es, best = grown
                changed = True
        if not changed:
            break
    return dict(m=m, ok=True, pats=[e.pat() for e in es], rec=best)


def main():
    if sys.argv[1] == 'regrow':
        # regrow RESULT BASE OUTDIR PROCS [LIMIT]: start from narrow.py's result.tsv
        resf, basef, outdir, procs = sys.argv[2], sys.argv[3], sys.argv[4], int(sys.argv[5])
        limit = int(sys.argv[6]) if len(sys.argv) > 6 else LIMIT
        base = {l.split('\t')[0]: l.rstrip('\n').split('\t') for l in open(basef) if l.strip()}
        rows = [l.rstrip('\n').split('\t') for l in open(resf) if '\tOK\t' in l]
        os.makedirs(outdir, exist_ok=True)
        log = open(os.path.join(outdir, 'log.tsv'), 'a')
        res = open(os.path.join(outdir, 'result.tsv'), 'a')
        with ThreadPoolExecutor(procs) as ex:
            futs = {ex.submit(regrow, r[0], base[r[0]][3], r[3].split(' '), outdir, limit, log): r for r in rows}
            for fu in as_completed(futs):
                r = futs[fu]
                d = fu.result()
                rec = d['rec']
                res.write('%s\t%s\t%s\t%s\t%s\t%.1f\t%s\t%s\n' % (
                    d['m'], r[1], 'OK' if d['ok'] else 'NO', ' '.join(d['pats']), rec['levels'], rec['secs'],
                    rec['classes'], rec['audit']))
                res.flush()
        res.write('DONE\n')
        return
    if sys.argv[1] == 'one':
        m = sys.argv[2]
        base = {l.split('\t')[0]: l.rstrip('\n').split('\t') for l in open(os.environ.get('BASE', 'base.tsv'))}
        info = base[m][3] if m in base else 'evtc'
        su = setup(info, os.environ.get('OUT', '.'), m)
        r = attempt(m, su, sys.argv[3:], int(os.environ.get('LIMIT', LIMIT)), sys.stdout)
        print(r)
        return
    basef, outdir, procs = sys.argv[1], sys.argv[2], int(sys.argv[3])
    limit = int(sys.argv[4]) if len(sys.argv) > 4 else LIMIT
    os.makedirs(outdir, exist_ok=True)
    rows = [l.rstrip('\n').split('\t') for l in open(basef) if l.strip() and not l.startswith('#')]
    log = open(os.path.join(outdir, 'log.tsv'), 'a')
    res = open(os.path.join(outdir, 'result.tsv'), 'a')
    with ThreadPoolExecutor(procs) as ex:
        futs = {ex.submit(narrow, r[0], r[3], r[2], outdir, limit, log): r for r in rows}
        for fu in as_completed(futs):
            r = futs[fu]
            try:
                d = fu.result()
            except Exception as e:  # keep going
                res.write('%s\t%s\tERROR %r\n' % (r[0], r[1], e))
                res.flush()
                continue
            rec = d['rec']
            res.write('%s\t%s\t%s\t%s\t%s\t%.1f\t%s\t%s\n' % (
                d['m'], r[1], 'OK' if d['ok'] else 'NO', ' '.join(d['pats']), rec['levels'], rec['secs'],
                rec['classes'], rec['audit']))
            res.flush()
    res.write('DONE\n')


if __name__ == '__main__':
    main()
