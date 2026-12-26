"""Emit `lean/Utmost/GeneraToGrill/Check.lean`: the Lean definitions of
`Utmost/GeneraToGrill/Program.lean` against `../../lab214/genera.py` on one
small Genera Tag system, by `decide`.

The system has three symbols: 0 of odd width, 1 the halt symbol (of even
width, so that the halt adjustment is seen to override the width), 2 of even
width. Compared: the whole program, the three encodings of each symbol, and
the queue and pointer of Grill Tag after one pass over the encoding of the
word `[0, 2]` (Lean's `GrillTag.step` against the loop below).

    python3 emit_check.py            # writes the Lean file
    cd ../../../../lean && lake build Utmost.GeneraToGrill.Check
"""
import os
import sys
from collections import deque

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'lab214'))
from genera import Genera, grill  # noqa: E402

WIDTH = [1, 0, 0]
PROD = [[(0, 2), (2, 0)], [(1, 0), (0, 1)], [(2, 1), (0, 0)]]
HALT = 1
WORD = [0, 2]


def code(bits):
    """A word as a binary numeral, behind a leading one."""
    n = 1
    for b in bits:
        n = 2 * n + b
    return n


def wrap(items, width=96, indent='  '):
    lines, line = [], indent
    for i, s in enumerate(items):
        piece = s + (', ' if i + 1 < len(items) else '')
        if len(line) + len(piece) > width:
            lines.append(line.rstrip())
            line = indent
        line += piece
    lines.append(line.rstrip())
    return '\n'.join(lines)


def main():
    g = Genera(WIDTH, PROD, HALT)
    runs = g.runs()
    a = g.a()

    # one pass of Grill Tag over the encoding of WORD
    queue = deque(b for y in WORD for b in g.enc_e(y))
    steps = len(queue)
    ptr = 0
    for _ in range(steps):
        if queue.popleft():
            queue.extend(grill(runs[ptr % len(runs)]))
        ptr += 1
    nxt, pos = g.generation(WORD, 0)
    assert list(queue) == [b for i, y in enumerate(nxt)
                           for b in (g.enc_l(y) if i % 2 == 0 else g.enc_r(y))]

    out = []
    out.append('import Utmost.GeneraToGrill')
    out.append('')
    out.append('/-!')
    out.append('# The construction against `genera.py`, on one small system')
    out.append('')
    out.append('Written by `universality/scripts/grill/genera-to-grill/emit_check.py` from')
    out.append('`universality/scripts/lab214/genera.py`; not edited by hand, and not')
    out.append('imported by anything: `lake build Utmost.GeneraToGrill.Check`.')
    out.append('')
    out.append('The system has three symbols: 0 of odd width, 1 the halt symbol (of even')
    out.append('width), 2 of even width; `a = %d` and the program has %d runs. Checked by' % (a, len(runs)))
    out.append('`decide`: the whole program, the three encodings of each symbol, and the')
    out.append('queue and pointer of Grill Tag after one pass over the encoding of the')
    out.append('word `%s`.' % WORD)
    out.append('-/')
    out.append('')
    out.append('namespace Utmost.GeneraToGrill.Check')
    out.append('')
    out.append('/-- The system of `emit_check.py`. -/')
    out.append('def G0 : Genera 3 where')
    out.append('  odd := fun y => %s' % ' || '.join('y.val == %d' % y for y in range(3) if WIDTH[y] == 1))
    out.append('  prod := fun y pos =>')
    out.append('    match y.val, pos with')
    for y in range(3):
        for p in (0, 1):
            pat = ('%d' % y) if y < 2 else '_'
            out.append('    | %s, %s => (%d, %d)' % (pat, 'true' if p else 'false', PROD[y][p][0], PROD[y][p][1]))
    out.append('  halt := %d' % HALT)
    out.append('')
    out.append('/-- A word as a binary numeral, behind a leading one. -/')
    out.append('def code (l : List Bool) : Nat := l.foldl (fun n b => 2 * n + b.toNat) 1')
    out.append('')
    out.append('/-- The program: `g.runs()`. -/')
    out.append('example : runs G0 = [')
    out.append(wrap([str(r) for r in runs], indent='    ') + '] := by')
    out.append('  decide +kernel')
    out.append('')
    for name, enc in (('encE', g.enc_e), ('encL', g.enc_l), ('encR', g.enc_r)):
        for y in range(3):
            bits = enc(y)
            out.append('/-- `g.%s(%d)`: %d bits. -/' % (enc.__name__, y, len(bits)))
            out.append('example : code (%s G0 %d) =' % (name, y))
            out.append('    %d := by' % code(bits))
            out.append('  decide +kernel')
            out.append('')
    out.append('/-- Grill Tag after %d steps on the encoding of `%s`: the queue is the' % (steps, WORD))
    out.append('    next generation `%s` in Encodings L and R. -/' % nxt)
    out.append('example :')
    out.append('    (fun c : GrillTag.Config => (code c.word, c.ptr))')
    out.append('        (iter (GrillTag.step (runs G0)) %d (GrillTag.init (word G0 [%s]))) =' % (
        steps, ', '.join(map(str, WORD))))
    out.append('      (%d,' % code(queue))
    out.append('        %d) := by' % ptr)
    out.append('  decide +kernel')
    out.append('')
    out.append('/-- The same numeral: that queue is `wordLR`. -/')
    out.append('example : code (wordLR G0 false [%s]) =' % ', '.join(map(str, nxt)))
    out.append('    %d := by' % code(queue))
    out.append('  decide +kernel')
    out.append('')
    out.append('end Utmost.GeneraToGrill.Check')
    out.append('')

    target = os.path.join(HERE, '..', '..', '..', '..', 'lean', 'Utmost', 'GeneraToGrill', 'Check.lean')
    with open(os.path.normpath(target), 'w') as f:
        f.write('\n'.join(out))
    print('wrote', os.path.normpath(target), '(a = %d, %d runs, %d steps)' % (a, len(runs), steps))


if __name__ == '__main__':
    main()
