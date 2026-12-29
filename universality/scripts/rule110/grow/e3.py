"""A + E3 as a write, exact CA: an X datum crosses a char at class 80, then
meets an E3 at each class mod 42.  Prints the products, the written d
(phase difference new Ebar - crossed char, both after the event), and the
surviving A's state against the new Ebar: its class at a d = 21 char
placed after it would be s + 21 with s = c - eps(c) of the virtual
crossing; here we report phi(new Ebar) - phi(A after) - 35, which is 0
exactly when the A sits in the imprint relation (as after a crossing).

python3 e3.py
"""
import glib
import slib
import st

if __name__ == '__main__':
    c0 = (0, 0)                       # the char
    vA = slib.A_for_class(80, c0, back=240)
    t0 = 0
    a, b = st.core_at('Ebar', c0, t0)
    seen = set()
    for dp in range(0, 84 * 3, 1):
        p = slib.phi(c0) - 59 + dp     # E3 phase: class dp against the datum after the char
        if (p - slib.phi(c0) - 7) % 14:
            continue
        cls = dp % 42
        if cls in seen:
            continue
        seen.add(cls)
        vE = glib.inst_with_phi('E3', p, b + 50, t0)
        items = [('A', vA), ('Ebar', c0), ('E3', vE)]
        f, out = slib.exact(items, settle=800)
        names = [(n, v) for n, v, ab in out]
        eb = [v for n, v in names if n == 'Ebar']
        As = [v for n, v in names if n == 'A']
        desc = ' '.join(n for n, v in names)
        extra = ''
        if len(eb) == 2:
            d = (slib.phi(eb[1]) - slib.phi(eb[0])) % 84
            extra += ' written d=%d (L=%d)' % (d, slib.Lsep((eb[1][0] - eb[0][0], eb[1][1] - eb[0][1])))
            if As:
                extra += ' A vs new Ebar: %d' % ((slib.phi(eb[1]) - slib.phi(As[-1]) - 35) % 84)
        print('class %2d (mod 42): %s%s' % (cls, desc, extra))
