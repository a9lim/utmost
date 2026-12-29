"""The near-miss tables this lane starts from, by cell."""
REG73 = '0RC1LA2LB_0RD2LB1LA_0RE1RC2RC_1RF1RD2RD_'
W73 = '_0LA1LG2LG'
P73 = {
    'FOLD': REG73 + '0LF1RD2LG_2LG0RC0LA' + W73,     # Grill Tag, 21, no halt
    'FH73': '0RC1LA2LB_0RD2LB1LA_0RE1RD2RC_1RF1RC2RD_0LF2RD1RC_2LG0LA0LA_0LA1LG2LG',  # parity queue, 21, no halt
    'N1': REG73 + '0LF2RC2RD_2LG---0LA' + W73,
    'M1': REG73 + '0LF2RD2RC_2LG---0LA' + W73,
    'N0': REG73 + '0LF1RC1RD_2LG0LA---' + W73,
    'M0': REG73 + '0LF1RD1RC_2LG0LA---' + W73,
    'SF': REG73 + '0LF1RD---_2LG0RC0LA' + W73,
}
P37 = {
    'G37': '0RB1LA2LA5LA6LA3LA4LA_4LA1RB2RC5RB6RB5LA4RB_3LA2RC1RB5RC6RC5RA3RC',
    'X37': '0RB1LA2LA5LA6LA3LA4LA_4LA1RB2RC5RB6RB3RB4RC_3LA2RC1RB5RC6RC5RA5LA',
    'T37PQ': '0RB1LA2LA5LA6LA3LA4LA_3LA1RB2RC5RB6RC4RB3RC_4LA2RC1RB5RC6RB5RA5LA',
    'SG37': '0RB1LA2LA5LA6LA3LA4LA_4LA1RB2RC5RB6RB---4RB_3LA2RC1RB5RC6RC5RA3RC',
    'D37': '0RB1LA2LA5LA6LA3LA4LA_4LA1RB2RC5RB6RB3RB3RC_3LA2RC1RB5RC6RC5RA---',
    'V37a': '0RB1LA2LA5LA6LA3LA4LA_4LA1RB2RC5RB6RB---3RB_3LA2RC1RB5RC6RC5RA4RC',
    'V37b': '0RB1LA2LA5LA6LA3LA4LA_4LA1RB2RC5RB6RB---3RC_3LA2RC1RB5RC6RC5RA4RB',
    'Y37': '0RB1LA2LA5LA6LA3LA4LA_4LA1RB2RC5RB6RB3RB---_3LA2RC1RB5RC6RC5RA3RC',
}

# (12, 2): the 22 halt-free 24-instruction parity-queue tables of
# ../../12x2.md section 0.2, rows U V W X L M A D B I E F renamed A..L.
_NAMES122 = 'UVWXLMADBIEF'


def _conv122(spec):
    out = []
    for row in spec.split('_'):
        r = ''
        for a in range(2):
            e = row[3 * a: 3 * a + 3]
            r += e if e == '---' else e[:2] + chr(65 + _NAMES122.index(e[2]))
        out.append(r)
    return '_'.join(out)


def _load122():
    import os
    p = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lab122', 'out', 's2_nohalt.txt')
    return {f'T{i:02d}': _conv122(l.strip()) for i, l in enumerate(open(p)) if l.strip()}


P122 = _load122()

# (4, 4): IPQ44, the integrating parity queue (../../5x4-architectures.md section 5)
P44 = {'IPQ44': '1LB1LA2LB3LA_2RC2LB1LA3LD_0LA1RC2RC3RC_---3RC3RC3LD'}
