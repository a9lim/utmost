# (4, 2): refining the walk's abstraction where A fails (2026-12-28)

The 248 sides of `../data/4x2-afail-holes.tsv`: the tail set is finite and V
passes, and only the walk check A fails (the abstract walk over K-prefix
words has a cycle outside the glider). The lead: look at what the spurious
cycles rest on, then refine the abstraction where it fails rather than
guess a measure (`4x2-blocks.md` sections 5 and "Where this leaves the
holes"; `4x2-extent.md` sections 6-10).

Scratch (probes) is in the session scratchpad, `lane-refine/`.

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean.

## Log

