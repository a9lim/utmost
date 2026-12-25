"""Probe `utmost rank` on the 49 open machines, one process per machine.

  python3 rankprobe.py [SECONDS] [WORKERS] [retry]   ->  rankprobe.tsv

Each machine gets SECONDS (default 45) before the probe is abandoned; a
timeout is recorded as such and says nothing about whether a rank exists.
With `retry`, only the machines recorded as timeouts in rankprobe.tsv are run
again (with the new SECONDS) and their rows replaced.
"""
import concurrent.futures
import csv
import os
import re
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
UTMOST = os.path.join(HERE, '..', '..', 'target', 'release', 'utmost')
DATA = os.path.join(HERE, '..', 'data', '4x2_open_span10_search_partial.tsv')


def probe(spec, seconds):
    t0 = time.time()
    try:
        p = subprocess.run([UTMOST, 'rank', spec], capture_output=True, text=True, timeout=seconds)
        out = p.stdout + p.stderr
    except subprocess.TimeoutExpired as e:
        return spec, 'timeout', '', '', '%.1f' % (time.time() - t0)
    side = re.search(r'side_states=(\S+) source=(\S+) classes=(\d+) marked=(\d+)', out)
    found = re.search(r'rank found and checked: (\d+) levels, dimensions (\S+),', out)
    if found:
        return spec, 'rank', side.group(0) if side else '', '%s levels %s' % found.groups(), '%.1f' % (time.time() - t0)
    no = re.search(r'NO RANK: .*', out)
    return spec, 'no rank', side.group(0) if side else '', no.group(0) if no else out.strip()[-120:], '%.1f' % (time.time() - t0)


def main():
    seconds = float(sys.argv[1]) if len(sys.argv) > 1 else 45
    workers = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    rows = [r for r in csv.DictReader(open(DATA), delimiter='\t') if r['status'] == 'open']
    specs = [r['machine'] for r in rows]
    out = os.path.join(HERE, 'rankprobe.tsv')
    old = {}
    if len(sys.argv) > 3 and sys.argv[3] == 'retry':
        old = {r['machine']: (r['machine'], r['result'], r['closed_set'], r['detail'], r['seconds'])
               for r in csv.DictReader(open(out), delimiter='\t')}
    todo = [s for s in specs if s not in old or old[s][1] == 'timeout']
    with concurrent.futures.ThreadPoolExecutor(workers) as ex:
        new = dict(zip(todo, ex.map(lambda s: probe(s, seconds), todo)))
    res = [new.get(s) or old[s] for s in specs]
    with open(os.path.join(HERE, 'rankprobe.tsv'), 'w') as f:
        f.write('machine\tresult\tclosed_set\tdetail\tseconds\n')
        for r in res:
            f.write('\t'.join(r) + '\n')
    print(sum(r[1] == 'rank' for r in res), 'rank;', sum(r[1] == 'no rank' for r in res), 'no rank;',
          sum(r[1] == 'timeout' for r in res), 'timeout')


if __name__ == '__main__':
    main()
