"""Probe what the 12-state table T12a appends and pops (cheap-queue.md 2)."""
import sys
from tm12 import *

T12A = {
    'U': ('0RA', '1RV'), 'V': ('0RU', '1RW'), 'W': ('0RD', '1RX'), 'X': ('1RW', '0RU'),
    'L': ('0LM', '1LL'), 'M': ('1LF', '1LL'), 'F': ('0RU', '1LL'),
    'A': ('0RB', '1RA'), 'B': ('0RI', '1RB'), 'I': ('1LL', '1RA'),
    'D': ('1RJ', '1RD'), 'J': ('---', '0RL'),
}
NAMES = 'UVWXLMFABIDJ'

def s2c(s):
    return [int(ch) for ch in s]

def one(tab, cmd, qs, gap=2):
    cmds = [cmd, cmd, cmd, cmd]   # register of 4, constant command
    t = dict(enumerate(layout(cmds, gap, s2c(qs))))
    used = set()
    try:
        pos, steps = cycle(tab, t, 0, used)
    except Halt:
        return 'HALT'
    reg, g, q = decode(t, pos)
    return ''.join(map(str, q)) + f'  (gap {g}, reg {reg})'

if __name__ == '__main__':
    tab = parse_rows(T12A)
    print(spec(T12A, NAMES))
    for qs in ['', '1', '11', '101', '1101', '10101', '11101', '1011', '110101', '1010101']:
        print(f'{qs:>8}  push -> {one(tab, 0, qs)}')
        print(f'{qs:>8}  pop  -> {one(tab, 1, qs)}')
