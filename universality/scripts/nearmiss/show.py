"""Print the groups of an nbhd.py report: python3 show.py out/X.json [--all] [--max N]"""
import json, sys
args = sys.argv[1:]
path = args[0]
allg = '--all' in args
mx = int(args[args.index('--max') + 1]) if '--max' in args else 30
r = json.load(open(path))
legit = [g for g in r if g['legit']]
hits = [g for g in r if g.get('hit')]
print(f'{len(r)} groups, {len(legit)} legit (one halt, commands delivered, no runaway on a nonempty queue), {len(hits)} hits')
for g in (r if allg else legit)[:mx]:
    print(f"--- size {g['size']} instr {g['instr']} used {g['used']} ends {g['ends']} best {g['best']} univ {g.get('best_univ')} stream {g['stream']} halt qlen {g.get('halt_qlen_min')}..{g.get('halt_qlen_max')}")
    print('   ', g['example'])
    print('   ', '; '.join(g['edits'][:4]))
    for k, v in sorted(g['dist'].items(), key=lambda kv: len(kv[1][0])):
        print(f'    vs {k}: differ on {v[0]} agree {v[1]} unknown {v[2]} cmdswap {v[3]} relabel {v[4]} halts where ref runs {v[5]}')
    print('    ' + g['system'].replace('\n', '\n    '))
