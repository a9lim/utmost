# Rule 110 detectors: the detector side, finished

Started 2026-12-28. Lane: make the detector side of the Rule 110 route
complete, so that if `R110.Universal R110.eventD` lands (sibling lane,
`rule110-eventd.md`) every cell it can move is ready. Pieces: (1) `R110D36`
at `(3, 6)` in Lean (`halts_iff`, `witness`), with its 106 bare
mis-simulations handled; (2) `(4, 4)` with the extra symbol a `1` cell,
the search finished; (3) the other `(3, 6)` candidates' events.
Background: [`rule110-engine.md`](rule110-engine.md) §2–4.

Scripts: [`scripts/rule110/detectors/`](scripts/rule110/detectors/).
Marks: **[ran]**, **[hand]**, **[read]**, **[lean]**, **[open]**, **[dead]**.

## Log (appended as work proceeds)

