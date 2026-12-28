#!/usr/bin/env python3
"""For a chunk whose kernel check failed: which of its witnesses fail their check.

    diagnose.py PART.lean OUT.lean

writes a module with the chunk's def and an #eval that lists the codes of the
entries whose witness does not pass `Witness.check` (run with `lake env lean`
from the Lake directory). Route rows are not looked at.
"""
import re, sys
src = open(sys.argv[1]).read()
k = re.search(r'^def (chunk\d+) :', src, re.M).group(1)
cut = src.index('set_option maxHeartbeats 0 in\ntheorem ')
body = src[:cut]
tail = f'''
#eval ({k}.entries.filter fun (e : Nat × Decidability.M4N2.Witness 4) =>
  !(Decidability.M4N2.Witness.check [] e.2 (Utmost.TM.ofCode 4 2 e.1))).map (·.1)

end {src.split("namespace ")[1].split()[0]}
'''
open(sys.argv[2], 'w').write(body + tail)
