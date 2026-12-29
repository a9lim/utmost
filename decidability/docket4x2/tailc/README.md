Probe tools of the tails lane (`../../targets/4x2-tails.md`), copied from
its scratch directory so the notes' references survive: the C closure of a
side's tail set (`c/closure.c`), the non-strict call variant (`rep.py`,
`repsweep.py`), `tight.py`, `pushers.py` and the rest. They read and write
`.pkl`/`.txt` caches (tail sets, learnt DFAs) that are not kept; rerunning
them regenerates those.
