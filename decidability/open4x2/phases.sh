#!/bin/zsh
# phases.sh SPEC CONFIG STEPS REGEX
# Direction-change snapshots of one run that match REGEX, printed as
# "step  config" with runs of a repeated cell written x^n.  Used to read off
# how the unbounded quantity changes from one phase to the next.
here=${0:A:h}
[[ -x "$here/sim" ]] || cc -O2 -o "$here/sim" "$here/sim.c"
"$here/sim" "$1" "$2" "$3" 1 100000000 | grep -E "$4|^halt|^running" | python3 -c '
import re,sys
for line in sys.stdin:
    p=line.split()
    if p[0] in ("halt","running"):
        tag=p[0]+" "; p=p[1:]
    else: tag=""
    cfg=" ".join(x for x in p[1:] if not x.startswith("(span") and not x.endswith(")"))
    cfg=cfg.replace(" ","")
    def rle(s):
        return re.sub(r"(0{4,}|1{4,})", lambda m: " %s^%d " % (m.group(0)[0], len(m.group(0))), s)
    def rle2(s):
        return re.sub(r"((?:01){3,}|(?:10){3,})", lambda m: " (%s)^%d " % (m.group(0)[:2], len(m.group(0))//2), s)
    print(tag+p[0], rle(rle2(cfg))[:230])
'
