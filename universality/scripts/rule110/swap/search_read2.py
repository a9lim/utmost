"""Leader vs character, deduplicated by geometry.

Leader: NA single A's, the first at v = (0, 0), the others at gaps 0..G
(every phase).  Character: NE Ebar's; the first one at one representative
of each of its 6 classes against the first A, the second at every offset
(phase 0..29, gap 14..40) from the first.  Outcome classes as in
search_read.py.  python3 search_read2.py NA NE [G]"""
import os, sys, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import st, lib2
from search_read import run, sig, vclass


def first_ebar_reps(lead_items, t0):
    reps = {}
    for j in range(30):
        for g in range(40, 54):
            spec = [(n, v[0], 0) for n, v in lead_items]
            try:
                items, _ = st.chain(lead_items_to_spec(lead_items) + [('Ebar', j, g)])
            except ValueError:
                continue
            k = st.kAE(items[0][1], items[-1][1])
            if k not in reps:
                reps[k] = (j, g)
    return reps


def lead_items_to_spec(lead):
    return lead


if __name__ == '__main__':
    NA, NE = int(sys.argv[1]), int(sys.argv[2])
    G = int(sys.argv[3]) if len(sys.argv) > 3 else 30
    leads = []
    for js in itertools.product(range(3), repeat=NA - 1):
        for gaps in itertools.product(range(0, G + 1), repeat=NA - 1):
            leads.append([('A', 0, 0)] + [('A', j, g) for j, g in zip(js, gaps)])
    seen = {}
    n = 0
    for lead in leads:
        # first Ebar: one per class against the first A
        reps = {}
        for j in range(30):
            for g in range(40, 54):
                items, t0 = st.chain(lead + [('Ebar', j, g)])
                k = st.kAE(items[0][1], items[-1][1])
                reps.setdefault(k, (j, g))
        for k, (j1, g1) in sorted(reps.items()):
            seconds = [None]
            if NE == 2:
                seconds = []
                rel = set()
                for j2 in range(30):
                    for g2 in range(14, 41):
                        items, t0 = st.chain(lead + [('Ebar', j1, g1), ('Ebar', j2, g2)])
                        d = st.canon('Ebar', (items[-1][1][0] - items[-2][1][0], items[-1][1][1] - items[-2][1][1]))
                        if d not in rel:
                            rel.add(d)
                            seconds.append((j2, g2))
            for sec in seconds:
                spec = lead + [('Ebar', j1, g1)] + ([('Ebar',) + sec] if sec else [])
                try:
                    items, out, ok = run(spec)
                except ValueError:
                    continue
                n += 1
                s = sig(out) + (('ok', ok),)
                seen.setdefault(s, []).append(items)
    print('%d runs, %d outcomes' % (n, len(seen)))
    for s, lst in sorted(seen.items(), key=lambda kv: (-len(kv[1]))):
        clean = not any(k in ('R', 'S', '?') for k, _ in s if k != 'ok')
        print('%s x%-4d %s   e.g. %s' % ('CLEAN' if clean else '     ', len(lst), s, lst[0]))
