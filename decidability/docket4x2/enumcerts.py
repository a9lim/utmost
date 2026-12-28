#!/usr/bin/env python3
"""Trail and walk certificates as one-line Lean terms, for the enumeration tool.

    enumcerts.py walk FILE[,FILE] [LIMIT]   rows of walk pass lists (machine, side, K, new, window, cap, steps)
    enumcerts.py trail FILE [LIMIT]   one machine a line, first field the spec

prints one line a machine that has a certificate: the machine in standard
format, a tab, and the certificate as a term of `Utmost.Walk.Cert m 2` or
`Utmost.Trail.Cert m 2`. `lean/Enum.lean` reads these files (`walk=` and
`trail=` of `enum emit`) and files a table of the core with the certificate
of any machine of its orbit, as a `via` when that machine is not the table
itself. Notes: ../targets/4x2-enumeration.md, section 8.

The certificates are those of `walkcert.py` (from the side and the K of the
pass list) and `trailcert.py` (`trailcert.classify`: the first side whose trail table
passes Typed's check 2, else the first that passes the growth check of
`Utmost/Grow.lean`). Nothing is proved here; the
kernel checks each one where the chunk is built.
"""
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))


def walk_term(spec, side, K, W=0, cap=64, steps=5000):
    import walkcert
    text = walkcert.lean_cert(walkcert.cert(spec, side, K, W, cap, steps), 'c')
    # `def c : Walk.Cert 4 2 where` and then one field a line at two spaces,
    # the search trees going on over deeper lines.
    fields = []
    for line in text.split('\n')[1:]:
        if re.match(r'^  [A-Za-z]\w* := ', line):
            fields.append(line.strip())
        else:
            fields[-1] += ' ' + line.strip()
    return '{ ' + ', '.join(fields) + ' }'


def trail_term(spec):
    import trailcert
    c = trailcert.classify(spec)
    if c is None:
        return None
    side, check, s = c
    return one_line(trailcert.cert(s, side, check == 'grow'))


def one_line(text):
    """A structure instance written one field a line, put on one line with
    commas between the fields."""
    out = []
    for line in text.split('\n'):
        x = line.strip()
        if out and re.match(r'^[A-Za-z]\w* := ', x):
            out.append(', ' + x)
        else:
            out.append((' ' if out else '') + x)
    return ''.join(out)


def main():
    kind, path = sys.argv[1], sys.argv[2]
    limit = int(sys.argv[3]) if len(sys.argv) > 3 else 10 ** 9
    n = 0
    if kind == 'walk':
        import walkcert
        for path1 in path.split(','):
            for spec, side, K, _, W, cap, steps in walkcert.pass_rows(path1):
                print(f'{spec}\t{walk_term(spec, side, K, W, cap, steps)}', flush=True)
                n += 1
                if n >= limit:
                    return
        return
    for line in open(path):
        f = line.rstrip('\n').split('\t')
        if not f[0] or f[0] == 'machine' or f[0].startswith('#'):
            continue
        if kind == 'trail':
            term = trail_term(f[0].split()[0])
        else:
            sys.exit('kind is walk or trail')
        if term is not None:
            print(f'{f[0].split()[0]}\t{term}', flush=True)
            n += 1
            if n >= limit:
                break


if __name__ == '__main__':
    main()
