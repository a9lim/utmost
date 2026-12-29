"""Section 5: domains of V37b at mean 2.

A domain is a cyclic word u of B groups (B a multiple of P) with B s in all,
read from phase p, whose emission is u again as a cyclic word: an infinite
stretch of u^inf maps to itself.  The emission of a group at entry q is
t^(q - a) s, so on the cyclic word the a of each new group is the run of s
before its t.  `domains(qs, B)` lists the cyclic classes (as tuples of a,
least rotation), with the shift: how far (in groups) the image of the
stretch is moved relative to the preimage, mod B, which sets the domain's
speed.  A domain must be its own image at the same phases (rotations
checked one by one).

    python3 domains.py QS B
"""
import itertools
import sys


def cyc_emit(qs, groups, p):
    """Emission of the cyclic word of `groups` read from phase p, as a cyclic
    list of a (None on a halt).  The s that close the last emissions wrap to
    the first new group."""
    P = len(qs)
    letters = []
    for i, a in enumerate(groups):
        q = qs[(p + i) % P]
        if a > q:
            return None
        letters += ['t'] * (q - a) + ['s']
    # cyclic: groups are s^a t; rotate so the word starts after a t
    if 't' not in letters:
        return None
    k = max(i for i, c in enumerate(letters) if c == 't')
    rot = letters[k + 1:] + letters[:k + 1]
    out, a = [], 0
    for c in rot:
        if c == 's':
            a += 1
        else:
            out.append(a)
            a = 0
    return out, len(letters) - (k + 1)   # trailing s moved to the front


def least_rot(w):
    return min(tuple(w[i:] + w[:i]) for i in range(len(w)))


def domains(qs, B):
    P = len(qs)
    found = {}
    for groups in itertools.product(range(max(qs) + 1), repeat=B):
        if sum(groups) != B:
            continue
        lr = least_rot(list(groups))
        if tuple(groups) != lr:
            continue
        for p in range(P):
            r = cyc_emit(qs, list(groups), p)
            if r is None:
                continue
            out, _ = r
            # a fixed point in place: the image is the same word at the same
            # phases (a rotation would move the pattern against the program)
            for i in range(B):
                rg = list(groups[i:] + groups[:i])
                ri = cyc_emit(qs, rg, (p + i) % P)
                if ri and ri[0] == rg:
                    found.setdefault(lr, []).append(((p + i) % P, i))
    return found


if __name__ == '__main__':
    qs = [int(c) for c in sys.argv[1].split(',')]
    B = int(sys.argv[2])
    d = domains(qs, B)
    print(qs, 'B', B, 'domains', len(d))
    for k, v in list(d.items())[:40]:
        print('  ', ''.join(str(x) for x in k), v)
