# `lean-upstream` — proofs used as their authors published them

A second Lake package, apart from [`../lean`](../lean/README.md). `../lean`
is standalone Lean 4 without Mathlib, and every proof in it is written in
this repository's definitions. This package is for a cell whose proof exists
elsewhere in Lean and is not carried over: it requires the other repository
at one commit, builds it with Mathlib, and proves that the machine it is
about is the machine `Utmost.TM m n` of this repository.

One cell is checked this way.

| Cell | Source | Here |
| --- | --- | --- |
| `(13, 2)` | [`haskallcurry/UTMs`](https://github.com/haskallcurry/UTMs) at commit `07f5d3c9b6a13ef50f8909d20ffa34b7a13f5e09`, `UTMs/Binary13/` | `Upstream/M13N2.lean` |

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
three files here a few seconds more: 2,686 jobs in all. The package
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

## How the model of `../lean` gets here

`lakefile.toml` declares a library `Utmost` with `srcDir = "../lean"` and
three roots: `Utmost/TM.lean`, `Halting.lean` and `Universality.lean`. The
same files are compiled a second time, by this package's Lean and into this
package's `.lake/`. `../lean` is not a Lake dependency of this package: as
one, a build here would rebuild `../lean/.lake/build` under another
toolchain, the emitted tables of `(2, 3)` and `(3, 2)` with it.

The three files compile under `v4.37.0` as they are. One thing to know
when writing against `Utmost.step` from outside its file, in either
toolchain: two `match` expressions that print alike and come from different
definitions are not unfolded against each other by `rfl`, so a lemma that
restates a step with a `match` of its own does not close. `Upstream/Join.lean`
states a step through a function (`act`) and proves it by cases on the
entry.
