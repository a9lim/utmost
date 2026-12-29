import Utmost.Exempt
import Utmost.Cell
import Decidability.M4N2.Counters.NestedShift

/-!
# `1LA0LB_1LC0RD_1LA---_0RB1RD`: the nested counter, decided

A hole of `(4, 2)` (code 3,757,654,125, group A of `decidability/data/4x2-aside-exempt.tsv`).
`A`: 0 → 1LA, 1 → 0LB. `B`: 0 → 1LC, 1 → 0RD. `C`: 0 → 1LA, 1 halts. `D`: 0 → 0RB, 1 → 1RD.
The notes are `decidability/targets/4x2-nested-counter.md`.

**The certificate.** The closed set is the `A:[0].*` walk on blanks. The rank has four levels
and falls at every step between two configurations outside the closed set and outside the
right frontier `ABCD:.*[0]`. The definitions from `machine` to `machine_decided_of_exempt` are
the output of

```bash
utmost rank '1LA0LB_1LC0RD_1LA---_0RB1RD' --sweep --exempt 'ABCD:.*[0]' --lean machine
```

unchanged.

**The proof.** Every frontier configuration halts, enters the closed set, or reaches a visit
in `D` to the right frontier, and from one `D` visit the machine halts, enters the closed set, or
reaches the next, whose word (the tape in tape order, at the visit) is given by the rule `Next`:
`v 1 1 y ↦ v 0 0 0 g(y) 1`, where `y` is a word over the tokens `0` and `0 0 1` and `g` sends
them to `1` and `1 0 0` (`visit`, `ends`, `frontier`). In run-length form `Next` is
`NestedShift.step` (`word`, `fwd`, with `turn_unique` for its uniqueness), and
`NestedShift.terminates` says that rule has no infinite chain, by a nested recursion on
run-length lists with a lexicographic measure (the proof is Gemini's, from a consult; see
`NestedShift.lean`). So `Next` has none (`next_wf`), and the hole is decided (`decided`).
-/

namespace Decidability.M4N2.Counters.Nested

/-- Standard-format TM (4, 2): `1LA0LB_1LC0RD_1LA---_0RB1RD` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 2, 1 => .halt
  | 3, 0 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | _, _ => .halt

def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 4 2
    [0, 1, 2, 3, 0, 3, 3, 3]
    [0, 1, 1, 1]
    0x3330303033f

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

/-- The configurations exempted from the rank: `ABCD:.*[0]`. -/
def machineExempt : Nat → Nat → Nat → Nat → Bool :=
  Utmost.Mitm.marksOfBits 4 2 2 0x1111111111111111

def machineRank : List Utmost.Level := [
  .ofPacked 4 2 4 2 1 2 0x1 0x1 0x5555 0x55 0xcc0cccdccc00c080cc00c4d0cc00c000,
  .ofPacked 4 2 4 2 2 1 0x1 0x1 0xbb31f111 0x1799 0x1030001010103010101000001000000050300000100070001010000010000000,
  .ofPacked 4 2 4 2 1 3 0x1 0x1 0x249249 0x249 0x28028a28218000400000210000800600410000400000,
  .ofPacked 4 2 4 2 3 1 0x1 0x1 0x83c1e0f0783c1e0f31 0xa4d269391 0x28140a06000008241028148241209048241028140a06000008241028148241209048241028140a06000008241028148241209048241028140a06000009048028149048209049048]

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

open Utmost

abbrev sA : Fin 4 := 0
abbrev sB : Fin 4 := 1
abbrev sC : Fin 4 := 2
abbrev sD : Fin 4 := 3

/-- The blank. -/
abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1

/-- `k` blanks. -/
abbrev zeros (k : Nat) : List (Fin 2) := List.replicate k O

/-- `k` ones. -/
abbrev ones (k : Nat) : List (Fin 2) := List.replicate k I

/-- The head of a half-tape, blank beyond its end. -/
def hd0 (l : List (Fin 2)) : Fin 2 := l.headD 0

/-- `machine` gets from `c` to `c'`. -/
abbrev Rch (c c' : Config 4 2) : Prop := Utmost.Reaches machine c c'

theorem rch_trans {a b c : Config 4 2} (h₁ : Rch a b) (h₂ : Rch b c) : Rch a c :=
  Utmost.Reaches.trans h₁ h₂

theorem rch_run {c c' : Config 4 2} (k : Nat) (h : run machine k c = c') : Rch c c' := ⟨k, h⟩

/-- The decider's stopping set: halted, or in the closed set. -/
abbrev Settles (c : Config 4 2) : Prop := Rank.Reaches machine (Rank.settled machineClosed) c

theorem settles_of_rch {c c' : Config 4 2} (h : Rch c c') (h' : Settles c') : Settles c :=
  Rank.reaches_of_reaches h h'

theorem settles_of_halts {c : Config 4 2} (h : Halts machine c) : Settles c :=
  Rank.reaches_settled_of_halts machineClosed machine c h

theorem ones_snoc (n : Nat) (u : List (Fin 2)) : ones (n + 1) ++ u = ones n ++ I :: u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show I :: (ones (n + 1) ++ u) = I :: (ones n ++ I :: u)
    rw [ih]

/-! ## Configurations

Half-tapes are lists outward from the head. `Ar w R` is `A` on the first cell of `w` (the rest
of `w` to its left), `Dc l v` is `D` on the first cell of `v` (the rest of `v` to its right),
and `Dv l` is a visit in `D` to the right frontier with `l` to its left. -/

def Ar (w R : List (Fin 2)) : Config 4 2 := .running sA ⟨w.tail, hd0 w, R⟩

def Dc (l v : List (Fin 2)) : Config 4 2 := .running sD ⟨l, hd0 v, v.tail⟩

def Dv (l : List (Fin 2)) : Config 4 2 := .running sD ⟨l, O, []⟩

/-- A visit in `D`: `D 0RB`, `B 1LC`, `C 1LA` write `1 1` and put `A` on the last cell. -/
theorem dv_ar (l : List (Fin 2)) : Rch (Dv l) (Ar l (ones 2)) :=
  rch_run 3 (by cases l <;> rfl)

/-! ## The walk in `A`

Tokens are written in tape order: `false` is `a = 0`, `true` is `b = 0 0 1`. The walk reads
them from the right: on `0` it writes `1`; on the `1` of `0 0 1` it writes `0`, `B` writes `1`
and `C` writes `1`. So it leaves `wk`: `a ↦ 1`, `b ↦ 1 1 0`. -/

def flat : List Bool → List (Fin 2)
  | [] => []
  | false :: zs => O :: flat zs
  | true :: zs => O :: O :: I :: flat zs

def wk : List Bool → List (Fin 2)
  | [] => []
  | false :: zs => I :: wk zs
  | true :: zs => I :: I :: O :: wk zs

/-- The rule's `g`: `a ↦ 1`, `b ↦ 1 0 0`. -/
def gw : List Bool → List (Fin 2)
  | [] => []
  | false :: zs => I :: gw zs
  | true :: zs => I :: O :: O :: gw zs

theorem flat_append (zs ws : List Bool) : flat (zs ++ ws) = flat zs ++ flat ws := by
  induction zs with
  | nil => rfl
  | cons z zs ih => cases z <;> simp [flat, ih]

theorem walk_a (L R : List (Fin 2)) : Rch (Ar (O :: L) R) (Ar L (I :: R)) :=
  rch_run 1 (by cases L <;> rfl)

theorem walk_b (L R : List (Fin 2)) : Rch (Ar (I :: O :: O :: L) R) (Ar L (I :: I :: O :: R)) :=
  rch_run 3 (by cases L <;> rfl)

theorem walk (zs : List Bool) (L R : List (Fin 2)) :
    Rch (Ar ((flat zs).reverse ++ L) R) (Ar L (wk zs ++ R)) := by
  induction zs generalizing L with
  | nil => exact ⟨0, rfl⟩
  | cons z zs ih =>
    cases z with
    | false =>
      have e : (flat (false :: zs)).reverse ++ L = (flat zs).reverse ++ (O :: L) := by
        simp [flat]
      rw [e]
      exact rch_trans (ih (O :: L)) (walk_a L _)
    | true =>
      have e : (flat (true :: zs)).reverse ++ L = (flat zs).reverse ++ (I :: O :: O :: L) := by
        simp [flat]
      rw [e]
      exact rch_trans (ih _) (walk_b L _)

/-- The turn: `1 1` under the walk becomes `0 0`, and `D` starts on the second. -/
theorem turn (v R : List (Fin 2)) : Rch (Ar (I :: I :: v) R) (Dc (O :: v) (O :: R)) :=
  rch_run 2 (by cases v <;> rfl)

/-- `1 0 1` under the walk halts. -/
theorem halt_w (v R : List (Fin 2)) : Halts machine (Ar (I :: O :: I :: v) R) :=
  ⟨3, by cases v <;> rfl⟩

/-! ## The closed set -/

/-- `A` on a blank with only blanks to its left is in the closed set. -/
theorem closed0 (R : List (Fin 2)) : Settles (Ar [] R) := by
  refine ⟨0, ?_⟩
  have hwf := Mitm.wellFormed_of_check machineClosed_check
  obtain ⟨_, hR, _, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have hr : machineClosed.classR R < 2 := machineClosed.classR_lt hR hdR R
  have key : ∀ b : Fin 2, machineClosed.nonhalt 0 0 0 b.val = true := by decide +kernel
  exact key ⟨_, hr⟩

theorem closed1 (R : List (Fin 2)) : Settles (Ar [I] R) :=
  settles_of_rch (rch_run 3 rfl) (closed0 (I :: I :: O :: R))

theorem closed2 (R : List (Fin 2)) : Settles (Ar [I, O] R) :=
  settles_of_rch (rch_run 3 rfl) (closed0 (I :: I :: O :: R))

/-! ## The sweep in `D`

`D` skips a `1`; on a `0` it steps to `B`, which zeroes the next cell (a `1`) and goes on in
`D`. Over what the walk left (`wk`, then the `1`s the visit wrote) it never meets `0 0`, so it
reaches the right frontier. `swp k p zs l` is the left half-tape at that visit, starting on a `0`
(`p = true`) or not, with `l` behind and `k + 1` ones at the end. -/

def swp (k : Nat) : Bool → List Bool → List (Fin 2) → List (Fin 2)
  | true, [], l => ones k ++ O :: O :: l
  | false, [], l => ones k ++ I :: l
  | true, false :: zs, l => swp k false zs (O :: O :: l)
  | true, true :: zs, l => swp k true zs (I :: O :: O :: l)
  | false, false :: zs, l => swp k false zs (I :: l)
  | false, true :: zs, l => swp k true zs (I :: I :: l)

theorem sw1 (l v : List (Fin 2)) : Rch (Dc l (I :: v)) (Dc (I :: l) v) :=
  rch_run 1 (by cases v <;> rfl)

theorem sw0 (l v : List (Fin 2)) : Rch (Dc l (O :: I :: v)) (Dc (O :: O :: l) v) :=
  rch_run 2 (by cases v <;> rfl)

theorem swOnes (k : Nat) (l : List (Fin 2)) : Rch (Dc l (ones k)) (Dv (ones k ++ l)) := by
  induction k generalizing l with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    rw [ones_snoc]
    exact rch_trans (sw1 l _) (ih _)

theorem sweep (k : Nat) (zs : List Bool) : ∀ l : List (Fin 2),
    Rch (Dc l (O :: (wk zs ++ ones (k + 1)))) (Dv (swp k true zs l)) ∧
    Rch (Dc l (wk zs ++ ones (k + 1))) (Dv (swp k false zs l)) := by
  induction zs with
  | nil =>
    intro l
    refine ⟨rch_trans (sw0 l (ones k)) (swOnes k _), ?_⟩
    show Rch (Dc l (ones (k + 1))) (Dv (ones k ++ I :: l))
    rw [← ones_snoc]
    exact swOnes (k + 1) l
  | cons z zs ih =>
    intro l
    cases z with
    | false =>
      exact ⟨rch_trans (sw0 l _) (ih _).2, rch_trans (sw1 l _) (ih _).2⟩
    | true =>
      exact ⟨rch_trans (sw0 l _) (rch_trans (sw1 _ _) (ih _).1),
        rch_trans (sw1 l _) (rch_trans (sw1 _ _) (ih _).1)⟩

theorem swp_eq (k : Nat) (zs : List Bool) : ∀ l : List (Fin 2),
    swp k true zs l = (O :: O :: (gw zs ++ ones k)).reverse ++ l ∧
    swp k false zs l = (I :: (gw zs ++ ones k)).reverse ++ l := by
  induction zs with
  | nil => intro l; constructor <;> simp [swp, gw]
  | cons z zs ih =>
    intro l
    cases z with
    | false => constructor <;> simp [swp, gw, (ih _).2]
    | true => constructor <;> simp [swp, gw, (ih _).1]

/-- One `D` visit to the next: walk, turn, sweep. -/
theorem visit (k : Nat) (zs : List Bool) (v : List (Fin 2)) :
    Rch (Ar ((flat zs).reverse ++ I :: I :: v) (ones (k + 1))) (Dv (swp k true zs (O :: v))) :=
  rch_trans (walk zs _ _) (rch_trans (turn v _) (sweep k zs (O :: v)).1)

/-! ## Every half-tape under the walk -/

/-- How the walk in `A` ends on a half-tape: at a `1 1`, at a `1 0 1`, or off the far end. -/
def Ends (L : List (Fin 2)) : Prop :=
  (∃ zs v, L = (flat zs).reverse ++ I :: I :: v) ∨
  (∃ zs v, L = (flat zs).reverse ++ I :: O :: I :: v) ∨
  (∃ zs, L = (flat zs).reverse ∨ L = (flat zs).reverse ++ [I] ∨ L = (flat zs).reverse ++ [I, O])

theorem ends_cons_a {L : List (Fin 2)} (h : Ends L) : Ends (O :: L) := by
  have e : ∀ zs : List Bool, (flat (zs ++ [false])).reverse = O :: (flat zs).reverse := by
    intro zs; simp [flat_append, flat]
  rcases h with ⟨zs, v, rfl⟩ | ⟨zs, v, rfl⟩ | ⟨zs, rfl | rfl | rfl⟩
  · exact Or.inl ⟨zs ++ [false], v, by rw [e]; rfl⟩
  · exact Or.inr (Or.inl ⟨zs ++ [false], v, by rw [e]; rfl⟩)
  · exact Or.inr (Or.inr ⟨zs ++ [false], Or.inl (by rw [e])⟩)
  · exact Or.inr (Or.inr ⟨zs ++ [false], Or.inr (Or.inl (by rw [e]; rfl))⟩)
  · exact Or.inr (Or.inr ⟨zs ++ [false], Or.inr (Or.inr (by rw [e]; rfl))⟩)

theorem ends_cons_b {L : List (Fin 2)} (h : Ends L) : Ends (I :: O :: O :: L) := by
  have e : ∀ zs : List Bool, (flat (zs ++ [true])).reverse = I :: O :: O :: (flat zs).reverse := by
    intro zs; simp [flat_append, flat]
  rcases h with ⟨zs, v, rfl⟩ | ⟨zs, v, rfl⟩ | ⟨zs, rfl | rfl | rfl⟩
  · exact Or.inl ⟨zs ++ [true], v, by rw [e]; rfl⟩
  · exact Or.inr (Or.inl ⟨zs ++ [true], v, by rw [e]; rfl⟩)
  · exact Or.inr (Or.inr ⟨zs ++ [true], Or.inl (by rw [e])⟩)
  · exact Or.inr (Or.inr ⟨zs ++ [true], Or.inr (Or.inl (by rw [e]; rfl))⟩)
  · exact Or.inr (Or.inr ⟨zs ++ [true], Or.inr (Or.inr (by rw [e]; rfl))⟩)

theorem ends : ∀ L : List (Fin 2), Ends L
  | [] => Or.inr (Or.inr ⟨[], Or.inl rfl⟩)
  | x :: L =>
    match x, L with
    | ⟨0, _⟩, L => ends_cons_a (ends L)
    | ⟨1, _⟩, [] => Or.inr (Or.inr ⟨[], Or.inr (Or.inl rfl)⟩)
    | ⟨1, _⟩, ⟨1, _⟩ :: v => Or.inl ⟨[], v, rfl⟩
    | ⟨1, _⟩, ⟨0, _⟩ :: [] => Or.inr (Or.inr ⟨[], Or.inr (Or.inr rfl)⟩)
    | ⟨1, _⟩, ⟨0, _⟩ :: ⟨1, _⟩ :: v => Or.inr (Or.inl ⟨[], v, rfl⟩)
    | ⟨1, _⟩, ⟨0, _⟩ :: ⟨0, _⟩ :: L => ends_cons_b (ends L)

/-- From `A` on any half-tape with `k + 1` ones to its right: it settles, or it reaches a `D`
    visit by `visit`. -/
theorem ar_step (k : Nat) (L : List (Fin 2)) :
    Settles (Ar L (ones (k + 1))) ∨
    ∃ zs v, L = (flat zs).reverse ++ I :: I :: v ∧
      Rch (Ar L (ones (k + 1))) (Dv (swp k true zs (O :: v))) := by
  rcases ends L with ⟨zs, v, rfl⟩ | ⟨zs, v, rfl⟩ | ⟨zs, h | h | h⟩
  · exact Or.inr ⟨zs, v, rfl, visit k zs v⟩
  · exact Or.inl (settles_of_rch (walk zs _ _) (settles_of_halts (halt_w v _)))
  · subst h
    have e : (flat zs).reverse = (flat zs).reverse ++ [] := (List.append_nil _).symm
    rw [e]
    exact Or.inl (settles_of_rch (walk zs [] _) (closed0 _))
  · subst h
    exact Or.inl (settles_of_rch (walk zs [I] _) (closed1 _))
  · subst h
    exact Or.inl (settles_of_rch (walk zs [I, O] _) (closed2 _))

/-! ## The rule on words

`Next w' w`: the word at the next `D` visit after the visit with word `w` (tape order) is
`w'`. The walk reads the tokens `0` and `0 0 1` from the right end of `w` until a `1 1`; then
`w = v 1 1 y` becomes `v 0 0 0 g(y) 1`. (A `1 0 1` halts and running off the far end is the
closed set; neither has a successor.) -/

def Next (w' w : List (Fin 2)) : Prop :=
  ∃ v zs, w = v ++ I :: I :: flat zs ∧ w' = v ++ O :: O :: O :: gw zs ++ [I]

/-- If `Next` has no infinite chain, every `D` visit settles. -/
theorem settles_dv (hT : ∀ w, Acc Next w) (w : List (Fin 2)) : Settles (Dv w.reverse) := by
  have hacc := hT w
  induction hacc with
  | intro w _ ih =>
    refine settles_of_rch (dv_ar _) ?_
    rcases ar_step 1 w.reverse with h | ⟨zs, v, hL, hR⟩
    · exact h
    · refine settles_of_rch hR ?_
      have hw : w = v.reverse ++ I :: I :: flat zs := by
        have := congrArg List.reverse hL
        simpa using this
      have e : swp 1 true zs (O :: v) = (v.reverse ++ O :: O :: O :: gw zs ++ [I]).reverse := by
        rw [(swp_eq 1 zs _).1]; simp
      rw [e]
      exact ih _ ⟨v.reverse, zs, hw, rfl⟩

theorem settles_ar (hT : ∀ w, Acc Next w) (k : Nat) (L : List (Fin 2)) :
    Settles (Ar L (ones (k + 1))) := by
  rcases ar_step k L with h | ⟨zs, v, _, hR⟩
  · exact h
  · refine settles_of_rch hR ?_
    have := settles_dv hT (swp k true zs (O :: v)).reverse
    rwa [List.reverse_reverse] at this

/-! ## From the frontier -/

theorem settles_congr {c c' : Config 4 2} (h : Config.Same c c') : Settles c ↔ Settles c' :=
  Rank.reaches_settled_congr (Mitm.wellFormed_of_check machineClosed_check) machine h

/-- `A` with `I` and blanks to its right settles like `A` with `I`. -/
theorem settles_ar_zeros (hT : ∀ w, Acc Next w) (k : Nat) (L : List (Fin 2)) (j : Nat) :
    Settles (Ar L (ones (k + 1) ++ zeros j)) := by
  refine (settles_congr (c' := Ar L (ones (k + 1))) ?_).2 (settles_ar hT k L)
  show sA = sA ∧ Tape.Same ⟨L.tail, hd0 L, ones (k + 1) ++ zeros j⟩ ⟨L.tail, hd0 L, ones (k + 1)⟩
  exact ⟨rfl, rfl, SameCells.refl _, sameCells_append_replicate (ones (k + 1)) j⟩

/-- Every configuration on a blank with only blanks to its right settles. -/
theorem frontier (hT : ∀ w, Acc Next w) (q : Fin 4) (l : List (Fin 2)) (j : Nat) :
    Settles (.running q ⟨l, O, zeros j⟩) := by
  match q with
  | ⟨0, _⟩ =>
    -- `A` writes `1` and walks
    exact settles_of_rch (rch_run 1 (by cases l <;> rfl)) (settles_ar_zeros hT 0 l j)
  | ⟨1, _⟩ =>
    -- `B` writes `1`; `C` halts on a `1` or writes `1` and walks
    match l with
    | [] => exact settles_of_rch (rch_run 2 rfl) (closed0 _)
    | ⟨1, _⟩ :: l => exact settles_of_halts ⟨2, rfl⟩
    | ⟨0, _⟩ :: l =>
      exact settles_of_rch (rch_run 2 (by cases l <;> rfl)) (settles_ar_zeros hT 1 l j)
  | ⟨2, _⟩ =>
    exact settles_of_rch (rch_run 1 (by cases l <;> rfl)) (settles_ar_zeros hT 0 l j)
  | ⟨3, _⟩ =>
    have hs : Config.Same (.running sD ⟨l, O, zeros j⟩ : Config 4 2) (Dv l) :=
      ⟨rfl, rfl, SameCells.refl _, sameCells_append_replicate [] j⟩
    refine (settles_congr hs).2 ?_
    have := settles_dv hT l.reverse
    rwa [List.reverse_reverse] at this

/-! ## The rule in run-length form

`NestedShift.step` is `Next` on run-length lists: `word e` spells `r₀ :: g₀ :: r₁ :: …` as
`1^{r₀} 0^{g₀+1} 1^{r₁} …`. Every word that ends in a `1` is blanks and then `word e` for a
list `e` with `NestedShift.Valid e`; every successor ends in a `1`; and the successor of
`0^c word e` is `0^c word e'` (`0^{c+3} word e'` after a left vanish) for `step e = next e' lv`.
Since the walk's reading of a word is unique (`turn_unique`), that is its only successor, and a
word whose list halts or closes has none. So `NestedShift.terminates` gives `next_wf`. -/

open NestedShift (Valid Succ Out)

/-- A run-length list as a word, in tape order. -/
def word : List Nat → List (Fin 2)
  | [] => []
  | [r] => ones r
  | r :: g :: e => ones r ++ zeros (g + 1) ++ word e

/-- The walk's tokens, read from the right (`(flat zs).reverse = rflat zs.reverse`). -/
def rflat : List Bool → List (Fin 2)
  | [] => []
  | false :: zs => O :: rflat zs
  | true :: zs => I :: O :: O :: rflat zs

theorem rflat_append (ys zs : List Bool) : rflat (ys ++ zs) = rflat ys ++ rflat zs := by
  induction ys with
  | nil => rfl
  | cons y ys ih => cases y <;> simp [rflat, ih]

theorem flat_reverse (zs : List Bool) : (flat zs).reverse = rflat zs.reverse := by
  induction zs with
  | nil => rfl
  | cons z zs ih => cases z <;> simp [flat, rflat_append, rflat, ih]

/-- Where the walk can stop: at a turn `1 1`, at a halt `1 0 1`, or off the far end. -/
def Stop (T : List (Fin 2)) : Prop :=
  (∃ v, T = I :: I :: v) ∨ (∃ v, T = I :: O :: I :: v) ∨ T = [] ∨ T = [I] ∨ T = [I, O]

/-- The walk reads a half-tape one way: a turn after the tokens `y₁` is the only stop. -/
theorem turn_unique : ∀ (y₁ y₂ : List Bool) (v₁ T : List (Fin 2)),
    rflat y₁ ++ I :: I :: v₁ = rflat y₂ ++ T → Stop T → y₁ = y₂ ∧ T = I :: I :: v₁
  | [], [], v₁, T, h, _ => ⟨rfl, h.symm⟩
  | [], false :: _, _, _, h, _ => by simp [rflat] at h
  | [], true :: _, _, _, h, _ => by simp [rflat] at h
  | false :: _, [], _, T, h, hT => by
    rcases hT with ⟨v, rfl⟩ | ⟨v, rfl⟩ | rfl | rfl | rfl <;> simp [rflat] at h
  | false :: y₁, false :: y₂, v₁, T, h, hT => by
    simp only [rflat, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨e, hT'⟩ := turn_unique y₁ y₂ v₁ T h hT
    exact ⟨by rw [e], hT'⟩
  | false :: _, true :: _, _, _, h, _ => by simp [rflat] at h
  | true :: _, [], _, T, h, hT => by
    rcases hT with ⟨v, rfl⟩ | ⟨v, rfl⟩ | rfl | rfl | rfl <;> simp [rflat] at h
  | true :: _, false :: _, _, _, h, _ => by simp [rflat] at h
  | true :: y₁, true :: y₂, v₁, T, h, hT => by
    simp only [rflat, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨e, hT'⟩ := turn_unique y₁ y₂ v₁ T h hT
    exact ⟨by rw [e], hT'⟩

theorem rev_turn (v : List (Fin 2)) (zs : List Bool) :
    (v ++ I :: I :: flat zs).reverse = rflat zs.reverse ++ I :: I :: v.reverse := by
  simp [flat_reverse]

theorem next_det {w w₁ w₂ : List (Fin 2)} (h₁ : Next w₁ w) (h₂ : Next w₂ w) : w₁ = w₂ := by
  obtain ⟨v₁, z₁, e₁, rfl⟩ := h₁
  obtain ⟨v₂, z₂, e₂, rfl⟩ := h₂
  have h := congrArg List.reverse (e₁.symm.trans e₂)
  rw [rev_turn, rev_turn] at h
  obtain ⟨hz, hv⟩ := turn_unique _ _ _ _ h (Or.inl ⟨_, rfl⟩)
  have hz' : z₁ = z₂ := by simpa using congrArg List.reverse hz
  have hv' : v₁ = v₂ := by
    simp only [List.cons.injEq, true_and] at hv
    simpa using congrArg List.reverse hv.symm
  subst hz' hv'; rfl

/-- A word whose reading stops anywhere but a turn has no successor. -/
theorem no_next {w w' : List (Fin 2)} {y : List Bool} {T : List (Fin 2)}
    (hw : w.reverse = rflat y ++ T) (hT : Stop T) (hne : ∀ v, T ≠ I :: I :: v) : ¬ Next w' w := by
  rintro ⟨v, zs, rfl, -⟩
  rw [rev_turn] at hw
  exact hne _ (turn_unique _ _ _ _ hw hT).2

theorem next_prefix {w w' : List (Fin 2)} (u : List (Fin 2)) (h : Next w' w) :
    Next (u ++ w') (u ++ w) := by
  obtain ⟨v, zs, rfl, rfl⟩ := h
  exact ⟨u ++ v, zs, by simp, by simp⟩

theorem zeros_add (a b : Nat) : zeros a ++ zeros b = zeros (a + b) :=
  List.replicate_append_replicate

theorem rep_snoc (a : Fin 2) (n : Nat) (u : List (Fin 2)) :
    List.replicate (n + 1) a ++ u = List.replicate n a ++ a :: u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show a :: (List.replicate (n + 1) a ++ u) = a :: (List.replicate n a ++ a :: u)
    rw [ih]

theorem flat_zeros : ∀ c : Nat, flat (List.replicate c false) = zeros c
  | 0 => rfl
  | c + 1 => by simp [flat, flat_zeros c, List.replicate_succ]

theorem gw_append (zs ws : List Bool) : gw (zs ++ ws) = gw zs ++ gw ws := by
  induction zs with
  | nil => rfl
  | cons z zs ih => cases z <;> simp [gw, ih]

theorem gw_ones : ∀ c : Nat, gw (List.replicate c false) = ones c
  | 0 => rfl
  | c + 1 => by simp [gw, gw_ones c, List.replicate_succ]

theorem step_one_closed {r : Nat} (hr : 1 ≤ r) (h : NestedShift.step [r] = .closed) : r = 1 := by
  simp only [NestedShift.step] at h
  split at h
  · cases h
  · split at h
    · cases h
    · omega

theorem step_cons_closed {r g : Nat} {e : List Nat} (hr : 1 ≤ r)
    (h : NestedShift.step (r :: g :: e) = .closed) : NestedShift.step e = .closed ∧ 1 ≤ g ∧ r = 1 := by
  simp only [NestedShift.step] at h
  cases hs : NestedShift.step e with
  | halt => simp [hs] at h
  | next e' lv => cases lv <;> simp [hs] at h
  | closed =>
    simp only [hs] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · exact ⟨rfl, by omega, by omega⟩

/-- The word after a gap of `g₀ + 2` cells and a closed list, as tokens, and what the rule's `g`
    makes of them. -/
theorem vanish_word (g₀ : Nat) (t : List Nat) (zs : List Bool) (hw : word (1 :: t) = I :: flat zs)
    (hgw : gw zs ++ [I] = word (t ++ [1])) :
    List.replicate (g₀ + 1 + 1) O ++ word (1 :: t) = flat (List.replicate g₀ false ++ true :: zs) ∧
    gw (List.replicate g₀ false ++ true :: zs) ++ [I] = word ((g₀ + 1) :: 1 :: t ++ [1]) := by
  constructor
  · rw [hw, rep_snoc, rep_snoc]
    simp [flat_append, flat_zeros, flat]
  · show _ = List.replicate (g₀ + 1) I ++ List.replicate (1 + 1) O ++ word (t ++ [1])
    rw [← hgw, gw_append, gw_ones]
    simp only [gw, List.append_assoc]
    rw [rep_snoc]
    rfl

/-- A closed list starts with a run of one, its word is a `1` and then tokens, and the rule's `g`
    turns those into the word of what follows a vanish. -/
theorem closed_word : ∀ {e : List Nat}, Valid e → NestedShift.step e = .closed →
    ∃ t zs, e = 1 :: t ∧ word e = I :: flat zs ∧ gw zs ++ [I] = word (t ++ [1]) ∧
      ∀ g, 1 ≤ g → Valid (g :: e ++ [1])
  | _, .one r hr, h => by
    have hr1 := step_one_closed hr h
    subst hr1
    exact ⟨[], [], rfl, rfl, rfl, fun g hg => .cons g 1 [1] hg (.one 1 (Nat.le_refl _))⟩
  | _, .cons r g e hr hv, h => by
    obtain ⟨hs, hg, rfl⟩ := step_cons_closed hr h
    obtain ⟨t, zs, rfl, hw, hgw, hval⟩ := closed_word hv hs
    obtain ⟨g₀, rfl⟩ : ∃ g₀, g = g₀ + 1 := ⟨g - 1, by omega⟩
    obtain ⟨h₁, h₂⟩ := vanish_word g₀ t zs hw hgw
    refine ⟨(g₀ + 1) :: 1 :: t, List.replicate g₀ false ++ true :: zs, rfl, ?_, h₂, ?_⟩
    · show [I] ++ List.replicate (g₀ + 1 + 1) O ++ word (1 :: t) = _
      rw [List.append_assoc, h₁]; rfl
    · intro g' hg'
      exact .cons g' 1 _ hg' (hval _ (by omega))

/-- Successors of valid lists are valid. -/
theorem valid_step : ∀ {e e' : List Nat} {lv : Bool}, Valid e → NestedShift.step e = .next e' lv → Valid e'
  | _, e', lv, .one r hr, h => by
    simp only [NestedShift.step] at h
    split at h
    · cases h; exact .cons _ 2 [1] (by omega) (.one 1 (Nat.le_refl _))
    · split at h
      · cases h; exact .one 1 (Nat.le_refl _)
      · cases h
  | _, e', lv, .cons r g e hr hv, h => by
    simp only [NestedShift.step] at h
    cases hs : NestedShift.step e with
    | halt => simp [hs] at h
    | next e₁ lv₁ =>
      have := valid_step hv hs
      cases lv₁ <;> simp [hs] at h <;> obtain ⟨rfl, rfl⟩ := h <;> exact .cons _ _ _ hr this
    | closed =>
      obtain ⟨t, zs, rfl, -, -, hval⟩ := closed_word hv hs
      simp only [hs] at h
      split at h
      · cases h
      · split at h
        · cases h; exact .cons _ 2 _ (by omega) (hval g (by omega))
        · split at h
          · cases h; exact hval g (by omega)
          · cases h

/-- One application of the rule is one `D` visit to the next (after a left vanish, with three
    more blanks in front). -/
theorem fwd : ∀ {e e' : List Nat} {lv : Bool}, Valid e → NestedShift.step e = .next e' lv →
    Next ((if lv then zeros 3 else []) ++ word e') (word e)
  | _, e', lv, .one r hr, h => by
    simp only [NestedShift.step] at h
    split at h
    · cases h
      obtain ⟨r₀, rfl⟩ : ∃ r₀, r = r₀ + 2 := ⟨r - 2, by omega⟩
      refine ⟨ones r₀, [], ?_, ?_⟩
      · show List.replicate (r₀ + 1 + 1) I = _
        rw [← List.append_nil (List.replicate (r₀ + 1 + 1) I), rep_snoc, rep_snoc]; rfl
      · show List.replicate (r₀ + 2 - 2) I ++ List.replicate (2 + 1) O ++ List.replicate 1 I = _
        simp [gw]
    · split at h
      · cases h
        rename_i h2
        subst h2
        exact ⟨[], [], rfl, rfl⟩
      · cases h
  | _, e', lv, .cons r g e hr hv, h => by
    simp only [NestedShift.step] at h
    cases hs : NestedShift.step e with
    | halt => simp [hs] at h
    | next e₁ lv₁ =>
      have ih := fwd hv hs
      cases lv₁ <;> simp [hs] at h <;> obtain ⟨rfl, rfl⟩ := h
      · simpa [word, List.append_assoc] using next_prefix (ones r ++ zeros (g + 1)) ih
      · have := next_prefix (ones r ++ zeros (g + 1)) (ih : Next (zeros 3 ++ word e₁) (word e))
        have e3 : ones r ++ zeros (g + 1) ++ (zeros 3 ++ word e₁) = word (r :: (g + 3) :: e₁) := by
          show _ = ones r ++ zeros (g + 3 + 1) ++ word e₁
          rw [show g + 3 + 1 = g + 1 + 3 by omega, ← zeros_add (g + 1) 3]
          simp only [List.append_assoc]
        show Next ([] ++ word (r :: (g + 3) :: e₁)) (ones r ++ zeros (g + 1) ++ word e)
        rw [List.nil_append, ← e3]
        exact this
    | closed =>
      obtain ⟨t, zs, rfl, hw, hgw, -⟩ := closed_word hv hs
      simp only [hs] at h
      split at h
      · cases h
      · rename_i hg
        obtain ⟨g₀, rfl⟩ : ∃ g₀, g = g₀ + 1 := ⟨g - 1, by omega⟩
        obtain ⟨h₁, h₂⟩ := vanish_word g₀ t zs hw hgw
        have hword : word (r :: (g₀ + 1) :: 1 :: t) =
            ones r ++ flat (List.replicate g₀ false ++ true :: zs) := by
          show ones r ++ List.replicate (g₀ + 1 + 1) O ++ word (1 :: t) = _
          rw [List.append_assoc, h₁]
        split at h
        · cases h
          obtain ⟨r₀, rfl⟩ : ∃ r₀, r = r₀ + 2 := ⟨r - 2, by omega⟩
          refine ⟨ones r₀, List.replicate g₀ false ++ true :: zs, ?_, ?_⟩
          · rw [hword]
            show List.replicate (r₀ + 1 + 1) I ++ _ = _
            rw [rep_snoc, rep_snoc]
          · show List.replicate (r₀ + 2 - 2) I ++ List.replicate (2 + 1) O ++
              word ((g₀ + 1) :: 1 :: t ++ [1]) = _
            rw [← h₂, Nat.add_sub_cancel]
            simp [List.append_assoc]
        · split at h
          · cases h
            rename_i h2
            subst h2
            refine ⟨[], List.replicate g₀ false ++ true :: zs, ?_, ?_⟩
            · rw [hword]; rfl
            · show zeros 3 ++ word ((g₀ + 1) :: 1 :: t ++ [1]) = _
              rw [← h₂]; rfl
          · cases h

/-- A list that halts has a `1 0 1` where the walk stops. -/
theorem halt_word : ∀ {e : List Nat}, Valid e → NestedShift.step e = .halt →
    ∃ v zs, word e = v ++ I :: O :: I :: flat zs
  | _, .one r hr, h => by
    simp only [NestedShift.step] at h
    split at h
    · cases h
    · split at h <;> cases h
  | _, .cons r g e hr hv, h => by
    simp only [NestedShift.step] at h
    cases hs : NestedShift.step e with
    | halt =>
      obtain ⟨v, zs, hw⟩ := halt_word hv hs
      exact ⟨ones r ++ zeros (g + 1) ++ v, zs, by simp [word, hw, List.append_assoc]⟩
    | next e₁ lv => cases lv <;> simp [hs] at h
    | closed =>
      obtain ⟨t, zs, rfl, hw, -, -⟩ := closed_word hv hs
      simp only [hs] at h
      split at h
      · rename_i hg
        subst hg
        obtain ⟨r₀, rfl⟩ : ∃ r₀, r = r₀ + 1 := ⟨r - 1, by omega⟩
        refine ⟨ones r₀, zs, ?_⟩
        show List.replicate (r₀ + 1) I ++ List.replicate (0 + 1) O ++ word (1 :: t) = _
        rw [hw, List.append_assoc, rep_snoc]
        rfl
      · split at h
        · cases h
        · split at h <;> cases h

theorem no_next_halt {e : List Nat} (hv : Valid e) (hs : NestedShift.step e = .halt) (c : Nat)
    (w' : List (Fin 2)) : ¬ Next w' (zeros c ++ word e) := by
  obtain ⟨v, zs, hw⟩ := halt_word hv hs
  refine no_next (y := zs.reverse) (T := I :: O :: I :: (zeros c ++ v).reverse) ?_
    (Or.inr (Or.inl ⟨_, rfl⟩)) (fun v h => by simp at h)
  rw [hw]
  simp [flat_reverse]

theorem no_next_closed {e : List Nat} (hv : Valid e) (hs : NestedShift.step e = .closed) (c : Nat)
    (w' : List (Fin 2)) : ¬ Next w' (zeros c ++ word e) := by
  obtain ⟨t, zs, -, hw, -, -⟩ := closed_word hv hs
  rw [hw]
  match c with
  | 0 =>
    exact no_next (y := zs.reverse) (T := [I]) (by simp [flat_reverse])
      (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (fun v h => by simp at h)
  | 1 =>
    exact no_next (y := zs.reverse) (T := [I, O]) (by simp [flat_reverse])
      (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (fun v h => by simp at h)
  | c + 2 =>
    have e : List.replicate (c + 1 + 1) O ++ I :: flat zs =
        flat (List.replicate c false ++ true :: zs) := by
      rw [rep_snoc, rep_snoc]; simp [flat_append, flat_zeros, flat]
    exact no_next (y := (List.replicate c false ++ true :: zs).reverse) (T := [])
      (by rw [show zeros (c + 2) = List.replicate (c + 1 + 1) O from rfl, e, flat_reverse]; simp)
      (Or.inr (Or.inr (Or.inl rfl))) (fun v h => by simp at h)

/-- Every word ending in a `1` is blanks and then the word of a valid list. -/
theorem snoc_word : ∀ x : List (Fin 2), ∃ c e, Valid e ∧ x ++ [I] = zeros c ++ word e
  | [] => ⟨0, [1], .one 1 (Nat.le_refl _), rfl⟩
  | b :: x => by
    obtain ⟨c, e, hv, h⟩ := snoc_word x
    match b, c, e, hv with
    | ⟨0, _⟩, c, e, hv => exact ⟨c + 1, e, hv, by simp [h]; rfl⟩
    | ⟨1, _⟩, c + 1, e, hv =>
      exact ⟨0, 1 :: c :: e, .cons 1 c e (Nat.le_refl _) hv, by simp [h, word]⟩
    | ⟨1, _⟩, 0, _, .one r hr =>
      exact ⟨0, [r + 1], .one _ (by omega), by simp [h, word]; rfl⟩
    | ⟨1, _⟩, 0, _, .cons r g e hr hv =>
      exact ⟨0, (r + 1) :: g :: e, .cons _ _ _ (by omega) hv, by simp [h, word]; rfl⟩

theorem acc_word {e : List Nat} (hv : Valid e) : ∀ c, Acc Next (zeros c ++ word e) := by
  have ha := NestedShift.terminates e hv
  revert hv
  induction ha with
  | intro e _ ih =>
    intro hv c
    refine ⟨_, fun w' hw' => ?_⟩
    cases hs : NestedShift.step e with
    | halt => exact absurd hw' (no_next_halt hv hs c w')
    | closed => exact absurd hw' (no_next_closed hv hs c w')
    | next e' lv =>
      have hf := next_prefix (zeros c) (fwd hv hs)
      have := next_det hw' hf
      subst this
      have hv' := valid_step hv hs
      cases lv
      · exact ih e' ⟨false, hs⟩ hv' c
      · have := ih e' ⟨true, hs⟩ hv' (c + 3)
        rwa [← zeros_add, List.append_assoc] at this

/-- `Next` has no infinite chain. -/
theorem next_wf (w : List (Fin 2)) : Acc Next w := by
  refine ⟨_, fun w' hw' => ?_⟩
  obtain ⟨v, zs, -, rfl⟩ := hw'
  obtain ⟨c, e, hv, h⟩ := snoc_word (v ++ O :: O :: O :: gw zs)
  rw [h]
  exact acc_word hv c

/-! ## The decider -/

/-- The right half-tapes of class 0 are the blank ones. -/
theorem blank_of_classR : ∀ R : List (Fin 2), machineClosed.classR R = 0 → R = zeros R.length
  | [], _ => rfl
  | x :: R, h => by
    have hwf := Mitm.wellFormed_of_check machineClosed_check
    obtain ⟨_, hR, _, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
    have hr : machineClosed.classR R < 2 := machineClosed.classR_lt hR hdR R
    have key : ∀ (b : Fin 2) (x : Fin 2), machineClosed.dR b.val x.val = 0 → b.val = 0 ∧ x = O := by
      decide +kernel
    obtain ⟨hb, hx⟩ := key ⟨_, hr⟩ x h
    subst hx
    exact congrArg (O :: ·) (blank_of_classR R hb)

/-- The classes `machineExempt` marks: a blank under the head, the right half-tape of
    class 0. -/
theorem machineExempt_spec : ∀ (a : Fin 4) (q : Fin 4) (s : Fin 2) (b : Fin 2),
    machineExempt a.val q.val s.val b.val = true → s = O ∧ b.val = 0 := by
  decide +kernel

/-- Given that `Next` terminates, every configuration in a class of `machineExempt` halts or
    enters the closed set. -/
theorem exempt_settles (hT : ∀ w, Acc Next w) (q : Fin 4) (t : Tape 2)
    (hin : (machineClosed.mark machineExempt).inN q t = true) :
    Rank.Reaches machine (Rank.settled machineClosed) (.running q t) := by
  rw [Mitm.mark_inN] at hin
  have hwf := Mitm.wellFormed_of_check machineClosed_check
  obtain ⟨hL, hR, hdL, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have hl : machineClosed.classL t.left < 4 := machineClosed.classL_lt hL hdL t.left
  have hr : machineClosed.classR t.right < 2 := machineClosed.classR_lt hR hdR t.right
  obtain ⟨hs, hb⟩ := machineExempt_spec ⟨_, hl⟩ q t.head ⟨_, hr⟩ hin
  cases t with
  | mk l hd r =>
    have hs' : hd = O := hs
    subst hs'
    have e : (⟨l, O, r⟩ : Tape 2) = ⟨l, O, zeros r.length⟩ :=
      congrArg (Tape.mk l O) (blank_of_classR r hb)
    rw [e]
    exact frontier hT q l r.length

/-- `machine` is the table of code 3,757,654,125, the hole's code in
    `decidability/data/4x2-holes.tsv`. -/
theorem code_eq : machine.code = 3757654125 := by decide +kernel

/-- Run `machine` until it halts or enters the closed set. -/
def decider : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches machineClosed machine
    (Rank.reaches_of_check_exempt machineClosed_check machineRank_check (exempt_settles next_wf))

/-- `1LA0LB_1LC0RD_1LA---_0RB1RD` halts from a configuration exactly when `decider` says so. -/
theorem decided_table : MachineDecidedBy machine decider :=
  machine_decided_of_exempt (exempt_settles next_wf)

/-- The same theorem for the machine of the hole's code. -/
theorem decided : MachineDecidedBy (TM.ofCode 4 2 3757654125) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact decided_table

end Decidability.M4N2.Counters.Nested
