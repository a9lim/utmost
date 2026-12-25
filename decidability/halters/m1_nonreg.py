from tm import *
T = parse(MACHINES['M1'])
print("M1: A: 1^u [0] 0^(v-1) 2 2   H=halt .=no halt within cap")
print("     v=" + ''.join(f'{v:2d}' for v in range(1, 13)))
for u in range(0, 13):
    row = []
    for v in range(1, 13):
        cfg = 'A:' + '1' * u + '[0]' + '0' * (v - 1) + '22'
        r = run(T, cfg, cap=200000)
        row.append(' H' if r[0] == 'halt' else ' .')
    print(f'u={u:2d}  ' + ''.join(row))
