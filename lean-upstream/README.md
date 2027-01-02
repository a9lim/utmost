# `lean-upstream` — proofs used as their authors published them

A second Lake package, apart from [`../lean`](../lean/README.md). `../lean`
is standalone Lean 4 without Mathlib, and every proof in it is written in
this repository's definitions. This package uses the upstream binary Turing
machine and stack proofs with Mathlib. It joins them to the definition of
`Utmost.TM m n` shared with the standalone package.

| Cell | Source | Here |
| --- | --- | --- |
| `(13, 2)` | [`haskallcurry/UTMs`](https://github.com/haskallcurry/UTMs) at commit `07f5d3c9b6a13ef50f8909d20ffa34b7a13f5e09`, `UTMs/Binary13/` | `Upstream/M13N2.lean` |
| `(5, 4)` | PQ54, found here; `Utmost.M5N4.halts_iff` in `../lean/Universality/M5N4.lean` | `Upstream/M5N4.lean` |
| `(11, 2)` | [Binary queue with a delayed halt](../universality/11x2.md) and the [shared compiler](Upstream/Parity/) | [`Upstream/M11N2.lean`](Upstream/M11N2.lean) and [`Upstream/M11N2/`](Upstream/M11N2/) |
| `(12, 2)` | [Binary queue with guarded samples](../universality/12x2-utm.md) and the [shared compiler](Upstream/Parity/) | [`Upstream/M12N2.lean`](Upstream/M12N2.lean) and [`Upstream/M12N2/`](Upstream/M12N2/) |
| `(7, 3)` | [Short parity queue](../universality/7x3.md), found here, and the upstream stack controller | [`Upstream/M7N3.lean`](Upstream/M7N3.lean) and [`Upstream/M7N3/`](Upstream/M7N3/) |
| `(3, 7)` | [Three-state transfer](../universality/3x7.md), found here, using the `(7, 3)` compiler | [`Upstream/M3N7.lean`](Upstream/M3N7.lean) |

## Building

```bash
cd lean-upstream
lake exe cache get   # Mathlib's compiled files, 9,211 of them
lake build
```

Lean `v4.37.0` (`lean-toolchain`) and Mathlib `v4.37.0`, both fixed by
`lake-manifest.json` with the revisions of Mathlib's own dependencies. On an
M5 Max, with Mathlib from the cache, the 287 modules of the source that the
`(13, 2)` theorems need (of its 380) take 52 seconds of wall time, and the
full build including the four new parity machines has 2,781 jobs. The package
directory `.lake/` comes to 7.9 GB, nearly all of it Mathlib, and is not in
git.

Nothing in the source runs code while it compiles: no `#eval`, `run_cmd`,
`initialize`, `IO` or `native_decide` in `UTMs/`, and the Lake file declares
one library and one executable that is not built here.

## What is in it

- `Upstream/Join.lean`: the two machine models, cell for cell. A binary
  machine upstream has a partial table and stops at an undefined
  instruction; a machine here has a halt that takes one step. `halts_join`
  says that two machines with the same table (`SameTable`) halt on the same
  configurations, and `toBinary` writes any `Utmost.TM m 2` as a machine
  upstream, so the machines their theorem simulates are the machines of this
  repository.
- `Upstream/M13N2.lean`: `machine : Utmost.TM 13 2` from its standard
  string, `same` (its table is the table upstream, 26 entries by
  evaluation), and the two statements below. One of the runs they publish is
  evaluated by the kernel in this model.

## What is proved for the `(13, 2)`

- `Upstream.M13N2.uniformWitness : Utmost.UniformUTMWitness machine`. The
  type the other cells have, with one difference: the definition is
  `noncomputable`. Their proof takes the layout of a simulated machine by
  `Classical.choice` from a proof that one exists
  (`UTMs.Binary13.hardware`), so the encoder is a function and cannot be
  run. In `../lean` an encoder is a program.
- `Upstream.M13N2.words_complete`: the words on which `machine` halts, from
  its start state on a tape blank elsewhere, are recursively enumerable, and
  every recursively enumerable set reduces to them by a primitive recursive
  map (`UTMs.REComplete`, on Mathlib's `REPred` and `Primrec`). Here the
  computability is part of the theorem. `words_undecidable` follows.

`#print axioms` gives `propext`, `Classical.choice` and `Quot.sound` for
both, and for their `universal` and `words_complete`.

## What is proved for the `(5, 4)`

- `Upstream.M5N4.uniformWitness : Utmost.UniformUTMWitness Utmost.M5N4.machine`,
  from state `C`. Upstream's program is cyclic groups of deletes then one
  append; PQ54 runs it rotated by one command with each append fused to the
  delete after it. `upstream_groups` runs upstream's machine one group at a
  time (from their `group` and `shortage` lemmas), `groups_fused` runs the
  fused program the same way, and `halts_opt` matches the two halting
  notions. A group with no deletes would put two appends side by side and
  break the fusing, and upstream's chosen layout (`hardware`) says nothing
  about its groups, so `hw` builds a layout the way upstream's `realizable`
  does and `groups_pos` reads off that every group is positive.
- `Upstream.M5N4.halts_input`: for every period with positive groups and
  every Good queue `w`, PQ54 halts on `encode P w` iff upstream's `(13, 2)`
  halts on `P.input w`; `encode` is computable.

- `Upstream.M5N4.words_complete`: the words on which PQ54 halts, from `C`
  with the head on the blank right of the word, are recursively enumerable,
  and every recursively enumerable set reduces to them by a primitive
  recursive map. Upstream's own `fixed_program_complete` hides its program
  inside an existential over `hardware`, so the reduction is rebuilt from its
  pieces (`Binary.Realizable.of_partrec`, `Stack.halts`,
  `Stack.payload_primrec`, which hold for any layout) with `hw`.
  `fixed_program_complete` is the form with one register; `halting_complete`
  is over all configurations.
- `Upstream/Halting.lean`, for every `Utmost.TM m n`: `halting_re` (halting
  is RE), `halts_re` for primitive recursive families of tapes, and
  `halts_cfg`, through `machineOf M`, the same table in upstream's model.

`#print axioms` gives `propext`, `Classical.choice` and `Quot.sound`; the
witness is `noncomputable` for the reason the `(13, 2)` one is, and the
computability is in `words_complete`.

## What is proved for the `(7, 3)`

`Upstream.M7N3.uniformWitness` is executable. `Enumerate.lean` forms
lists of all possible letters and messages from the finite lists in a
source machine. `Layout.lean` assigns them addresses, and `Marks.lean`
decodes the address at each query. The compiler constructs both the
program and the data. Its tapes are far too large to materialize for a
general simulation.

`fixed_program_complete` gives one power-of-two command period with
RE-complete halting as a function of its binary queue. `words_complete`
allows any ternary word from state A, and `halting_complete` allows any
configuration. All three use primitive recursive reductions. The axiom
audit for these results and the uniform witness gives `propext`,
`Classical.choice` and `Quot.sound`. The standalone simulation
`Utmost.M7N3.halts_iff` uses only `propext` and `Quot.sound` under Lean 4.32.2.

See the [construction and proof map](../universality/7x3.md).

## What is proved for the `(3, 7)`

[`Upstream/M3N7.lean`](Upstream/M3N7.lean) transfers the compiler
using the two physical `halts_iff` theorems. `uniformWitness` is executable.
In addition to the three RE-completeness results above,
`fixed_prefix_complete` fixes the literal initial segment of the tape,
allowing an arbitrary suffix over 1 and 2. The axiom audits agree with
those of `(7, 3)` under each toolchain.

## What is proved for `(11, 2)` and `(12, 2)`

[`Upstream/M11N2.lean`](Upstream/M11N2.lean) and
[`Upstream/M12N2.lean`](Upstream/M12N2.lean) each give an executable
`uniformWitness` and prove `fixed_program_complete`,
`fixed_prefix_complete`, `words_complete` and `halting_complete`.
In `fixed_prefix_complete` only the binary suffix varies. The axiom
audit reports `propext`, `Classical.choice` and `Quot.sound`.

[`Upstream/Parity/`](Upstream/Parity/) contains the common packet and stack
compiler. `Encoding.lean` brings together the separate sampling and tile
lemmas of `M7N3`, `M11N2` and `M12N2`. The binary formats certify both
neighbours of every sample, including during shutdown.
[`Upstream/Paired.lean`](Upstream/Paired.lean) also verifies the existence
of a sample in the program, needed for [the delayed halt](../universality/11x2.md).

## How the model of `../lean` gets here

`lakefile.toml` declares a library `Utmost` with `srcDir = "../lean"` and
the roots `Utmost/TM.lean`, `Halting.lean`, `Universality.lean`,
`Simulation.lean`, `Sweep.lean` and `OptStep.lean`, and a library
`Universality` with roots `Universality/M5N4.lean`,
`Universality/M7N3.lean`, `Universality/M3N7.lean`, `Universality/M11N2.lean`
and `Universality/M12N2.lean`. The same files
are compiled a second time, by this package's Lean and into this
package's `.lake/`. `../lean` is not a Lake dependency of this package: as
one, a build here would rebuild `../lean/.lake/build` under another
toolchain, the emitted tables of `(2, 3)` and `(3, 2)` with it.

The shared files compile under `v4.37.0` as they are. One thing to know
when writing against `Utmost.step` from outside its file, in either
toolchain: two `match` expressions that print alike and come from different
definitions are not unfolded against each other by `rfl`, so a lemma that
restates a step with a `match` of its own does not close. `Upstream/Join.lean`
states a step through a function (`act`) and proves it by cases on the
entry.
