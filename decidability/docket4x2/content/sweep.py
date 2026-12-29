#!/usr/bin/env python3
"""sweep.py JOBS LIMIT CONC OUT: JOBS lines 'machine<TAB>pattern' ('-' for none; several
patterns joined by ' && ' become several --refine). Appends 'machine pattern verdict left secs'."""
import sys, subprocess, time, re, os
from concurrent.futures import ThreadPoolExecutor
U = os.environ.get('UTMOST', os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','..','target','release','utmost'))
jobs = [l.rstrip('\n').split('\t') for l in open(sys.argv[1]) if l.strip() and not l.startswith('#')]
limit = int(sys.argv[2]); conc = int(sys.argv[3]); out = sys.argv[4]
extra = os.environ.get('EXTRA', '').split()
certs = os.environ.get('CERTS')
def one(j):
    m, p = j[0], j[1]
    args = [U, 'rank', m, '--time-limit', str(limit), '--threads', '2'] + extra
    if p != '-':
        for q in p.split(' && '): args += ['--refine', q]
    if certs: args += ['--certs-out', certs]
    t0 = time.time()
    try:
        r = subprocess.run(args, capture_output=True, text=True, timeout=limit + 120)
        text = r.stdout + r.stderr
    except subprocess.TimeoutExpired:
        text = 'timeout'
    ok = 'rank found and checked' in text
    mm = re.search(r'(\d+) class transitions are left', text)
    head = re.search(r'side_states=(\S+).*classes=(\d+) marked=(\d+) transitions=(\d+)', text)
    lv = re.search(r'(NO RANK|RANK)[^\n]*', text)
    line = '%s\t%s\t%s\t%s\t%s\t%.1f\t%s' % (m, p, 'OK' if ok else 'NO', mm.group(1) if mm else '-',
        ' '.join(head.groups()) if head else text.strip().split('\n')[-1][:80], time.time() - t0, lv.group(0)[:90] if lv else '')
    with open(out, 'a') as f: f.write(line + '\n')
    print(line, flush=True)
with ThreadPoolExecutor(conc) as ex: list(ex.map(one, jobs))
