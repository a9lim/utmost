Probes of the content lane (`../../targets/4x2-content.md`). They read visits with `../ind/vis.py` and
`../walkabs.py`; `sweep.py` runs this checkout's `target/release/utmost` ($UTMOST overrides). The `res*.tsv`
are the rank sweeps of section 3 (machine, pattern, OK/NO, transitions left, side states and classes,
seconds, the search's last line). `maxt.c` and `tmat.c` build with `cc -O2`.
