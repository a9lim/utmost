import UTMs.Binary13.Complete
import Upstream.Join

/-!
# The universal machine with 13 states and 2 symbols, by the proof upstream

`uniformWitness : Utmost.UniformUTMWitness machine` and `words_complete`, for
the machine

`0RB1RA_0RE1RB_1RF1RC_0RJ0LC_1RH1RA_0RI0LG_0LH1LG_1LD1LG_---1LG_0RA1RK_0RJ1RL_0RC1RM_1RL0RJ`

started in its seventh state (`G`) on the first bit of a finite word, on a
tape blank elsewhere. Its thirteen states, in the order of the string, are
called `A B D F I J L M P U V W X` where it comes from. It has 25
instructions and one halt, at `(I, 0)`.

The machine and the proof are those of the repository `haskallcurry/UTMs` on
GitHub (2026-12-27), and nothing of the proof is repeated here: this package
requires that repository at one commit and builds it with Mathlib. What is
here is the join of `Upstream/Join.lean`. `same` says that `machine` has the
table upstream, entry for entry; with it the theorems of
`UTMs/Binary13/Universal.lean` and `Complete.lean` hold for `machine`, and
the binary machines they simulate are the machines `Utmost.TM m 2` of this
repository.

Two statements come out.

- `uniformWitness` is the witness the other cells have, with one difference:
  it is `noncomputable`. Upstream takes the layout of a source machine by
  `Classical.choice` from a proof that one exists (`UTMs.Binary13.hardware`),
  so `encodeTape` is a function that cannot be run.
- `words_complete` says what can be computed, and says it in the theorem:
  the words on which `machine` halts are recursively enumerable, and every
  recursively enumerable set reduces to them by a primitive recursive map
  (`UTMs.REComplete`, on the definitions of Mathlib).
-/

namespace Upstream.M13N2

open UTMs

/-- Standard-format TM (13, 2): `0RB1RA_0RE1RB_1RF1RC_0RJ0LC_1RH1RA_0RI0LG_0LH1LG_1LD1LG_---1LG_0RA1RK_0RJ1RL_0RC1RM_1RL0RJ` -/
def machine : Utmost.TM 13 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 0, 1 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .R ⟨4, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨5, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .R ⟨9, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 4, 0 => .step ⟨1, by omega⟩ .R ⟨7, by omega⟩
  | 4, 1 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 5, 0 => .step ⟨0, by omega⟩ .R ⟨8, by omega⟩
  | 5, 1 => .step ⟨0, by omega⟩ .L ⟨6, by omega⟩
  | 6, 0 => .step ⟨0, by omega⟩ .L ⟨7, by omega⟩
  | 6, 1 => .step ⟨1, by omega⟩ .L ⟨6, by omega⟩
  | 7, 0 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 7, 1 => .step ⟨1, by omega⟩ .L ⟨6, by omega⟩
  | 8, 0 => .halt
  | 8, 1 => .step ⟨1, by omega⟩ .L ⟨6, by omega⟩
  | 9, 0 => .step ⟨0, by omega⟩ .R ⟨0, by omega⟩
  | 9, 1 => .step ⟨1, by omega⟩ .R ⟨10, by omega⟩
  | 10, 0 => .step ⟨0, by omega⟩ .R ⟨9, by omega⟩
  | 10, 1 => .step ⟨1, by omega⟩ .R ⟨11, by omega⟩
  | 11, 0 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 11, 1 => .step ⟨1, by omega⟩ .R ⟨12, by omega⟩
  | 12, 0 => .step ⟨1, by omega⟩ .R ⟨11, by omega⟩
  | 12, 1 => .step ⟨0, by omega⟩ .R ⟨9, by omega⟩
  | _, _ => .halt

/-- The state the machine starts in: `L` upstream, the seventh row. -/
def startState : Fin 13 := ⟨6, by omega⟩

/-- A state upstream as its row in the string. -/
def row : Binary13.State → Fin 13
  | .A => ⟨0, by omega⟩ | .B => ⟨1, by omega⟩ | .D => ⟨2, by omega⟩ | .F => ⟨3, by omega⟩
  | .I => ⟨4, by omega⟩ | .J => ⟨5, by omega⟩ | .L => ⟨6, by omega⟩ | .M => ⟨7, by omega⟩
  | .P => ⟨8, by omega⟩ | .U => ⟨9, by omega⟩ | .V => ⟨10, by omega⟩ | .W => ⟨11, by omega⟩
  | .X => ⟨12, by omega⟩

/-- The table of `machine` is the table upstream: 26 entries, each by
    evaluation. -/
theorem same : SameTable Binary13.machine machine row := by
  intro s b
  cases s <;> cases b <;> rfl

/-- A finite word under and to the right of the head. -/
def input (w : List Bool) : Utmost.Tape 2 :=
  Utmost.Tape.ofList (w.map bit)

theorem conf_start (w : List Bool) :
    conf row (Binary13.start w) = .running startState (input w) := by
  cases w <;> rfl

/-- Halting on a word, here and upstream. -/
theorem halts_word (w : List Bool) :
    Utmost.HaltsFrom machine startState (input w) ↔ Halts Binary13.step (Binary13.start w) := by
  have h := halts_join same (Binary13.start w)
  rw [conf_start] at h
  exact h.symm

/-- The first run upstream publishes, evaluated here by the kernel: on the
    word `1000011110001` the machine takes 68 instructions and then its halt. -/
example : Utmost.HaltsFrom machine startState
    (input [true, false, false, false, false, true, true, true, true, false, false, false, true]) :=
  ⟨69, by decide⟩

example : (Utmost.run machine 68 (.running startState
    (input [true, false, false, false, false, true, true, true, true, false, false, false, true]))).isHalted
    = false := by
  decide

/-! ## The theorems upstream, for `machine` -/

/-- Every machine `M : Utmost.TM m 2`, from any state on any finite tape,
    halts exactly when `machine` halts on the word upstream gives for it.

    `noncomputable`: the layout of `M` in that word is `UTMs.Binary13.hardware`,
    taken by `Classical.choice`. -/
noncomputable def uniformWitness : Utmost.UniformUTMWitness machine where
  startState := startState
  encodeTape M q t := input (Binary13.word (toBinary M) ⟨q, untape t⟩)
  correct M q t :=
    (halts_word _).trans ((Binary13.universal (toBinary M) _).trans (halts_toBinary M q t))

/-- The words on which `machine` halts are recursively enumerable, and every
    recursively enumerable set reduces to them by a primitive recursive map. -/
theorem words_complete :
    REComplete fun w : List Bool => Utmost.HaltsFrom machine startState (input w) := by
  simp only [halts_word]
  exact Binary13.words_complete

theorem words_undecidable :
    ¬ ComputablePred fun w : List Bool => Utmost.HaltsFrom machine startState (input w) :=
  words_complete.undecidable

end Upstream.M13N2
