import Utmost.Exempt
import Utmost.Cell

/-!
# `1LA0LB_1LC0RD_1LA---_0RB1RD`: the nested counter, reduced to a rule on words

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

**What is proved here.** Every frontier configuration halts, enters the closed set, or reaches
a visit in `D` to the right frontier, and from one `D` visit the machine halts, enters the
closed set, or reaches the next, whose word (the tape in tape order, at the visit) is given by
the rule `Next`: `v 1 1 y ↦ v 0 0 0 g(y) 1`, where `y` is a word over the tokens `0` and
`0 0 1` and `g` sends them to `1` and `1 0 0`. So the hole is decided as soon as `Next` has no
infinite chain: `decided_of_terminates`.

**What is open.** That hypothesis. The notes (§2–§4) have the rule in run-length form (the
"shift"), a potential that falls by exactly one at every step but a merge into an odd gap, an
argument that no local product potential works, and exact counts.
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

/-- The hole is decided once the rule `Next` on words has no infinite chain. -/
theorem decided_of_terminates (hT : ∀ w, Acc Next w) :
    MachineDecidedBy (TM.ofCode 4 2 3757654125)
      (Rank.decideOfReaches machineClosed machine
        (Rank.reaches_of_check_exempt machineClosed_check machineRank_check (exempt_settles hT))) := by
  rw [← code_eq, TM.ofCode_code]
  exact machine_decided_of_exempt (exempt_settles hT)

end Decidability.M4N2.Counters.Nested
