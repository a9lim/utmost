import Utmost.Exempt

/-!
# `1LB1LA---_2LA0RB1RB` is decided

`A`: `0 → 1LB`, `1 → 1LA`, `2` halts. `B`: `0 → 2LA`, `1 → 0RB`, `2 → 1RB`.

State `B` runs right over nonzero cells, taking one from each, to the first
`0`; there it writes `2` and turns. The machine then walks left: `A` passes a
`1`, and on a `0` writes `1` and hands over to `B`; `B` on a `0` writes `2` and
hands back; `B` on a nonzero cell takes one from it and runs right again; `A`
on a `2` halts. Running back, `B` takes one from every cell the walk wrote. So
a *round*, from `B` on the blank at the right end of the tape to `B` on the
next blank, does this to the cells left of the head, read from the head
outwards in phase `A` (`cell`):

| phase, value | value after the round | phase out |
|---|---|---|
| `A`, 1 | 0 | `A` |
| `A`, 0 | 0 | `B` |
| `B`, 0 | 1 | `A` |
| `B`, 1 or 2 | one less | the walk ends here |
| `A`, 2 | | halt |

and it puts a `1` in front of them. A walk that reaches the end of the left
half-tape runs over blanks for ever.

No closed set and rank were found for this machine: which cell a walk turns
at depends on the parities of the zeros right of it, and those change with
every round (`decidability/targets/2x3-docket.md`). It is decided here by a
three-part certificate (`Utmost/Exempt.lean`):

- `machineClosed`, a closed set of configurations that never halt. It holds
  every configuration with no `2` at or left of the head.
- `machineExempt`, the configurations `B:L[0]` with nothing but blanks to the
  right, for every left word `L`: the start of a round. `exempt_settles`
  proves that each of them halts or enters the closed set.
- `machineRank`, a rank that falls at every step between configurations
  outside both: it follows a run to the next start of a round, through the
  cells right of the head that have not been swept yet.

`exempt_settles` is an induction on a potential (`pot`). The *lookahead* of a
cell is the phases in which the next three walks reach it; for the cell next
to the head that is `A`, `A`, `B`, and it is passed down the word by `cell`.
The potential is the sum over the cells of a weight of (lookahead, value).
A round is walk 1, so the potential after it is the same sum with walks 2 to
4 over the new values, and both sums run along one path of the automaton of
four walks. The weights `wt` and a function `hh` on the states of that
automaton satisfy one inequality on each of its edges (`edge_ok`), which
summed along the word (`drop`) says that a round lowers the potential by at
least 1 (`pot_round`). The weights come from an integer programme
(`decidability/docket2x3/quadpot.py`); only `edge_ok` and `turn_ok`, which
the kernel evaluates, are trusted.

`decided` is the result: halting of the machine from every state and every
finite tape is decided by running it until it halts or enters
`machineClosed`.
-/

namespace Decidability.M2N3.Quadratic1

open Utmost

/-! ## The certificate -/

-- utmost rank 1LB1LA---_2LA0RB1RB --exempt 'B:.*[0]' --splits 1 --lean machine
/-- Standard-format TM (2, 3): `1LB1LA---_2LA0RB1RB` -/
def machine : Utmost.TM 2 3 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 0, 2 => .halt
  | 1, 0 => .step ⟨2, by omega⟩ .L ⟨0, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 1, 2 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | _, _ => .halt

def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 2 3 4 2
    [0, 0, 1, 2, 3, 3, 1, 2, 3, 3, 3, 3]
    [0, 1, 1, 1, 1, 1]
    0xcc003fcf

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

/-- The configurations exempted from the rank: `B:.*[0]`. -/
def machineExempt : Nat → Nat → Nat → Nat → Bool :=
  Utmost.Mitm.marksOfBits 2 3 2 0x40040040040

def machineRank : List Utmost.Level := [
  .ofPacked 2 3 4 2 1 2 0x1 0x1 0x555555 0x555 0x444066440006444060000000,
  .ofPacked 2 3 4 2 2 1 0x1 0x1 0x799b59799999 0x99d999 0xa0a0e000e0e0a0a000000060a0a060006000000000000000,
  .ofPacked 2 3 4 2 1 3 0x1 0x1 0x249249249 0x9249 0xa00a28410000018210600800000000000,
  .ofPacked 2 3 4 2 2 1 0x1 0x1 0x9bb91b99b999 0xdd9999 0x303040004040202000000040002040000000000000000000]

theorem machineRank_check :
    Utmost.Rank.check (machineClosed.exempt machineExempt) machineRank machine = true := by decide +kernel

/-- Halting of `machine` from every state and finite tape is decided, by running it until it
    halts or enters the closed set, given that every configuration of `machineExempt` does one
    of the two. -/
theorem machine_decided_of_exempt
    (hE : ∀ q t, (machineClosed.mark machineExempt).inN q t = true →
      Utmost.Rank.Reaches machine (Utmost.Rank.settled machineClosed) (.running q t)) :
    Utmost.MachineDecidedBy machine
      (Utmost.Rank.decideOfReaches machineClosed machine
        (Utmost.Rank.reaches_of_check_exempt machineClosed_check machineRank_check hE)) :=
  Utmost.machineDecidedBy_of_rank_exempt machineClosed_check machineRank_check hE

/-! ## States, symbols and the classes of the certificate -/

abbrev sA : Fin 2 := 0
abbrev sB : Fin 2 := 1

/-- The blank. -/
abbrev c0 : Fin 3 := 0
abbrev c1 : Fin 3 := 1
abbrev c2 : Fin 3 := 2

theorem symbol_cases (x : Fin 3) : x = c0 ∨ x = c1 ∨ x = c2 := by revert x; decide

theorem state_cases (q : Fin 2) : q = sA ∨ q = sB := by revert q; decide

/-- The run from `c` halts or enters the closed set. -/
abbrev Settles (c : Config 2 3) : Prop := Rank.Reaches machine (Rank.settled machineClosed) c

theorem settles_of_reaches {c c' : Config 2 3} (h : Reaches machine c c') (h' : Settles c') :
    Settles c :=
  Rank.reaches_of_reaches h h'

theorem settles_of_halts {c : Config 2 3} (h : Halts machine c) : Settles c :=
  Rank.reaches_settled_of_halts machineClosed machine c h

/-- The right automaton has two states: `0` for a blank half-tape and `1` for
    any other. -/
theorem classR_spec (r : List (Fin 3)) :
    (machineClosed.classR r = 0 → SameCells r []) ∧ machineClosed.classR r < 2 := by
  induction r with
  | nil => exact ⟨fun _ => SameCells.refl _, by decide⟩
  | cons x xs ih =>
    obtain ⟨h0, hlt⟩ := ih
    have hc : machineClosed.classR xs = 0 ∨ machineClosed.classR xs = 1 := by omega
    show (machineClosed.dR (machineClosed.classR xs) x.val = 0 → _) ∧
      machineClosed.dR (machineClosed.classR xs) x.val < 2
    rcases hc with hc | hc <;> rcases symbol_cases x with rfl | rfl | rfl <;> rw [hc]
    · exact ⟨fun _ => (h0 hc).blank_cons, by decide⟩
    all_goals exact ⟨fun h => absurd h (by decide), by decide⟩

/-- The left automaton has four states. -/
theorem classL_lt (l : List (Fin 3)) : machineClosed.classL l < 4 := by
  induction l with
  | nil => decide
  | cons x xs ih =>
    have hc : machineClosed.classL xs = 0 ∨ machineClosed.classL xs = 1 ∨
        machineClosed.classL xs = 2 ∨ machineClosed.classL xs = 3 := by omega
    show machineClosed.dL (machineClosed.classL xs) x.val < 4
    rcases hc with hc | hc | hc | hc <;> rcases symbol_cases x with rfl | rfl | rfl <;> rw [hc] <;>
      decide

/-- The closed set holds every configuration on a blank with nothing but
    blanks to its left: there the walk goes on for ever. -/
theorem closed_blank : ∀ (q : Fin 2) (b : Fin 2), machineClosed.nonhalt 0 q.val 0 b.val = true := by
  decide

/-- A walk that has reached the end of the left half-tape is in the closed
    set. -/
theorem settles_nil (q : Fin 2) (R : List (Fin 3)) : Settles (.running q (Tape.atL [] R)) :=
  ⟨0, closed_blank q ⟨machineClosed.classR R, (classR_spec R).2⟩⟩

/-- The classes `machineExempt` marks: state `B` on a blank with blanks to its
    right. -/
theorem machineExempt_spec : ∀ (a : Fin 4) (q : Fin 2) (s : Fin 3) (b : Fin 2),
    machineExempt a.val q.val s.val b.val = true → q = sB ∧ s = c0 ∧ b.val = 0 := by
  decide

/-! ## A round on words -/

/-- The phase in which a walk reaches a cell: `A` or `B`, or `D` for a walk
    that has ended further right. -/
inductive Ph where
  | A | B | D
  deriving DecidableEq

/-- What a walk in phase `p` does to a cell of value `v`: the value after the
    round, and the phase in which the walk goes on. A walk that halts (`A` on
    a `2`) counts as ended and leaves the cell. -/
def cell (v : Fin 3) (p : Ph) : Fin 3 × Ph :=
  match p, v.val with
  | .A, 0 => (c0, .B)
  | .A, 1 => (c0, .A)
  | .A, _ => (v, .D)
  | .B, 0 => (c1, .A)
  | .B, 1 => (c0, .D)
  | .B, _ => (c1, .D)
  | .D, _ => (v, .D)

/-- The word after a walk that enters it in phase `p`. Words are stored like
    the left half-tape, nearest cell first. -/
def walkL : Ph → List (Fin 3) → List (Fin 3)
  | _, [] => []
  | p, v :: l => (cell v p).1 :: walkL (cell v p).2 l

/-- The phase in which the walk leaves the word. -/
def out : Ph → List (Fin 3) → Ph
  | p, [] => p
  | p, v :: l => out (cell v p).2 l

/-- Whether the walk halts in the word: it meets a `2` in phase `A`. -/
def hit : Ph → List (Fin 3) → Bool
  | _, [] => false
  | p, v :: l => (decide (p = .A) && decide (v = c2)) || hit (cell v p).2 l

theorem walkL_D : ∀ l : List (Fin 3), walkL .D l = l
  | [] => rfl
  | v :: l => by
    show v :: walkL .D l = v :: l
    rw [walkL_D l]

theorem out_D : ∀ l : List (Fin 3), out .D l = .D
  | [] => rfl
  | _ :: l => out_D l

theorem hit_D : ∀ l : List (Fin 3), hit .D l = false
  | [] => rfl
  | _ :: l => hit_D l

/-- The phase of a state of the machine. -/
def ph (q : Fin 2) : Ph := if q = sA then .A else .B

theorem loops_c1 : machine.loops .R sB c1 = true := rfl
theorem loops_c2 : machine.loops .R sB c2 = true := rfl

/-- What `B` leaves on its way right: one less. -/
abbrev dec : Fin 3 → Fin 3 := machine.write sB

theorem dec_snoc (R X : List (Fin 3)) (w : Fin 3) :
    (w :: R).reverse.map dec ++ X = R.reverse.map dec ++ dec w :: X := by
  rw [List.reverse_cons, List.map_append, List.append_assoc]
  rfl

/-! ## The machine follows the round -/

/-- `B` on the blank at the right end of the tape, with `L` to its left: the
    start of a round. -/
def S (L : List (Fin 3)) : Config 2 3 := .running sB (Tape.atR L [])

/-- A walk in state `q` on the nearest cell of `l`, with the cells `R` it has
    written behind it. It halts, or reaches the end of `l`, or turns, and
    then `B` runs back over `R` to the start of the next round. -/
theorem walk_settles : ∀ (l R : List (Fin 3)) (q : Fin 2), R.all (machine.loops .R sB) = true →
    (hit (ph q) l = false → out (ph q) l = .D →
      Settles (S (R.reverse.map dec ++ walkL (ph q) l))) →
    Settles (.running q (Tape.atL l R))
  | [], R, q, _, _ => settles_nil q R
  | v :: l, R, q, hR, h => by
    rcases state_cases q with rfl | rfl <;> rcases symbol_cases v with rfl | rfl | rfl
    · -- `A` on a 0: write 1, go on as `B`
      refine settles_of_reaches (Reaches.atL_left machine (q := sA) (a := c0) (w := c1) (q' := sB)
        rfl l R) ?_
      refine walk_settles l (c1 :: R) sB (all_cons_of loops_c1 hR) fun h1 h2 => ?_
      rw [dec_snoc]
      exact h h1 h2
    · -- `A` on a 1: go on
      refine settles_of_reaches (Reaches.atL_left machine (q := sA) (a := c1) (w := c1) (q' := sA)
        rfl l R) ?_
      refine walk_settles l (c1 :: R) sA (all_cons_of loops_c1 hR) fun h1 h2 => ?_
      rw [dec_snoc]
      exact h h1 h2
    · -- `A` on a 2: halt
      exact settles_of_halts ⟨1, step_atL_halt machine (q := sA) (a := c2) rfl l R⟩
    · -- `B` on a 0: write 2, go on as `A`
      refine settles_of_reaches (Reaches.atL_left machine (q := sB) (a := c0) (w := c2) (q' := sA)
        rfl l R) ?_
      refine walk_settles l (c2 :: R) sA (all_cons_of loops_c2 hR) fun h1 h2 => ?_
      rw [dec_snoc]
      exact h h1 h2
    · -- `B` on a 1: take it and run back
      have s1 := Reaches.atL_right machine (q := sB) (a := c1) (w := c0) (q' := sB) rfl l R
      have s2 := Reaches.sweepR machine sB R hR (c0 :: l) []
      rw [List.append_nil] at s2
      refine settles_of_reaches (s1.trans s2) ?_
      have h' := h (hit_D l) (out_D l)
      have e : walkL (ph sB) (c1 :: l) = c0 :: l := by
        show c0 :: walkL .D l = c0 :: l
        rw [walkL_D]
      rw [e] at h'
      exact h'
    · -- `B` on a 2: take one and run back
      have s1 := Reaches.atL_right machine (q := sB) (a := c2) (w := c1) (q' := sB) rfl l R
      have s2 := Reaches.sweepR machine sB R hR (c1 :: l) []
      rw [List.append_nil] at s2
      refine settles_of_reaches (s1.trans s2) ?_
      have h' := h (hit_D l) (out_D l)
      have e : walkL (ph sB) (c2 :: l) = c1 :: l := by
        show c1 :: walkL .D l = c1 :: l
        rw [walkL_D]
      rw [e] at h'
      exact h'

/-- A round: from its start the machine halts, or enters the closed set, or
    gets to the start of the next round, on the word after the walk with a
    `1` in front. -/
theorem round_settles (L : List (Fin 3))
    (h : hit .A L = false → out .A L = .D → Settles (S (c1 :: walkL .A L))) : Settles (S L) :=
  settles_of_reaches (Reaches.atR_nil_left machine (q := sB) (w := c2) (q' := sA) rfl L)
    (walk_settles L [c2] sA (all_cons_of loops_c2 rfl) h)

end Decidability.M2N3.Quadratic1
