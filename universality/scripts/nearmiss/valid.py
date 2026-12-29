"""Re-screen (7, 3) legit neighbours against the bit queue on Valid words.

The bit queue (lean/Utmost/BitQueue.lean) is universal on queues made of
the words 1 and 0 1 (`Valid`): every 0 followed by a 1. Random words are
mostly not Valid, so a neighbour that runs the bit queue only on Valid
queues would be missed by nbhd.py's comparison. Each legit group of the
given files is run on Valid instances and compared on every record with the
bit queue, under both cell polarities and both command polarities.

    python3 valid.py out/N1-2.json ...
"""
import json
import random
import sys

import layouts as LY
import refs as RF
import tm
from spaced import spaced_word

SW = bytes.maketrans(b'\x01\x02', b'\x02\x01')


def bq(cmd, q, inv_cells, inv_cmd):
    if inv_cmd:
        cmd = 1 - cmd
    if inv_cells:
        r = RF.bq73(cmd, q.translate(SW))
        return None if r is None else r.translate(SW)
    return RF.bq73(cmd, q)


def main():
    L = LY.L73
    rng = random.Random(9)
    progs = [c for c, _ in LY.instances(L, 7, 200)]
    out = []
    for inv_cells in (False, True):
        a, b = (2, 1) if inv_cells else (1, 2)
        insts = [(c, spaced_word(rng, rng.randint(1, 10), a, b, False)) for c in progs]
        for path in sys.argv[1:]:
            leg = [g for g in json.load(open(path)) if g['legit']]
            found = 0
            for g in leg:
                M = tm.Machine(*tm.parse(g['example']))
                runs = [LY.run(M, L, c, w) for c, w in insts]
                for inv_cmd in (False, True):
                    bad = long_halts = halts = 0
                    for recs, end in runs:
                        bad += sum(1 for cmd, q, q2 in recs if not isinstance(cmd, int) or bq(cmd, q, inv_cells, inv_cmd) not in (None, q2))
                        if end[0] == 'halt':
                            halts += 1
                            long_halts += len(end[4]) > 2
                        elif end[0] == 'broken' or (end[0] == 'runaway' and len(end[3]) > 1):
                            bad += 1
                    if bad == 0 and long_halts == 0:
                        found += 1
                        out.append((path, inv_cells, inv_cmd, g['example'], g['edits'][:2], halts))
            print(f'cells {"inverted" if inv_cells else "as is"}: {path}: {len(leg)} legit, {found} run the bit queue on Valid words, halting only near empty')
    for x in out:
        print('SURVIVES', *x)


if __name__ == '__main__':
    main()
