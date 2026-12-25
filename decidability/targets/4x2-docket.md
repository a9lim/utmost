# The `(4, 2)` docket: what the certificate search leaves of a sample of the core

Started 2026-12-25. Companion to [`4x2-structure.md`](4x2-structure.md)
(section 21) and modelled on [`2x3-docket.md`](2x3-docket.md).

The core of `(4, 2)` is 114,161 strongly connected machines. A random
sample of 4,000 of them was put to `utmost rank` at 30 s a machine: 3,859
got a closed set and a rank, and 141 did not
(`../data/4x2-core-sample4000-no-certificate.tsv`: 109 timed out, 30 have a
closed set and no rank, 2 have no closed set). This file is the record of
those 141: which have a certificate after all and how it was found, what
the others do, and what kind of proof each kind needs.

Marks:

- **kernel**: emitted as a Lean module (`docket --lean`) and passed
  `decide +kernel`, with `#print axioms` showing `propext` and `Quot.sound`.
- **rust**: checked by `Mitm::check` and `rank::check`, the Rust mirrors of
  the Lean checkers (`utmost rank 4 2 --from … --certs … --no-search`).
- **run**: checked by running the machine, over the range stated.
- **hand**: an argument by hand, not checked by a program.
- **guess**: believed, not checked.

Files: certificates in `../data/4x2-certs-docket.txt`; scripts and run
records in `../docket4x2/`.

## Log

Findings are appended here as they come, newest last; the summary at the
end of the file is rewritten from them.

- The 141 split as 109 `timeout`, 30 `no-rank`, 2 `no-closed-set`. Of the
  30 `no-rank`, 24 have a closed set with one state a side and 14
  transitions: the search took the *empty* set (every start up to span 6
  halts) and the rank has nothing to condition on but the machine state and
  the head symbol. This is the situation of the `(2, 3)` docket.
