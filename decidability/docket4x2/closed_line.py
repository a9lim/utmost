#!/usr/bin/env python3
"""closed_line.py SPEC [UTMOST ARGS...]: the closed set the Rust rank search uses for SPEC, as the first six
fields of a certificate line (machine, side counts, side automata, marked set), read off the `Mitm.ofTables`
literal of `utmost rank SPEC --lean X ARGS`. The rank need not be found: the literal is printed either way
only when it is, so pass an `--exempt` that lets one through; the closed set does not depend on it."""
import re
import subprocess
import sys
import os

here = os.path.dirname(os.path.abspath(__file__))
exe = os.path.join(here, '..', '..', 'target', 'release', 'utmost')
spec = sys.argv[1]
out = subprocess.run([exe, 'rank', spec, '--lean', 'X', '--threads', '1'] + sys.argv[2:],
                     capture_output=True, text=True).stdout
m = re.search(r'def XClosed : Utmost\.Mitm :=\s*Utmost\.Mitm\.ofTables (\d+) (\d+) (\d+) (\d+)\s*'
              r'\[([0-9, ]*)\]\s*\[([0-9, ]*)\]\s*(0x[0-9a-f]+)', out)
if not m:
    sys.exit('no closed set in the output')
_, _, kl, kr, dl, dr, bits = m.groups()
print('\t'.join([spec, kl, kr, dl.replace(' ', ''), dr.replace(' ', ''), bits[2:]]))
