import Utmost.HeavyReturn
import Decidability.M4N2.Heavy.Wall
import Utmost.Cell

/-!
# `1LB---_0LC1LC_1RD0LA_0RC0RD` (#40): decided by simulation, every excursion comes back

A hole of `(4, 2)` (`decidability/data/4x2-holes.tsv`, code 4,108,644,056), with its frontier on
the left and its step potential heavy on the right. This module works with the reflected table
`1RB---_0RC1RC_1LD0RA_0LC0LD` (`machine`), whose frontier is on the right as in `Heavy/H44.lean`,
and turns the result around with `machineDecidedBy_reflect` (`decided`). `A`: 0 → 1RB, 1 halts.
`B`: 0 → 0RC, 1 → 1RC. `C`: 0 → 1LD, 1 → 0RA. `D`: 0 → 0LC, 1 → 0LD.

**The proof.** `Utmost.HeavyReturn.reaches_left_walk` with the low-cell certificate (`cond`), the
walkers off the left end (`C` and `D` on a blank with nothing to their left write `1 0 1 0 …`
leftward for ever, the whole closed set `machineClosed`), and `Returns`, which follows from `exc`
by `Wall.hret_of_exc`: from `A`, `B` or `C` (the states a right move enters) on any tape, the run
halts or comes back left of its start. So every run halts or reaches the walker, and simulation
until then decides the machine.

**Why every excursion comes back** (`decidability/targets/4x2-heavy-counter.md` §1). An
excursion comes back in `C` or `D`, and one that comes back in `C` leaves a 0 on its first cell.
`B` and `C` hand on to `A` one or two cells further, so everything rests on `A`, read in blocks:
- `1 …` halts, `0 1 0 …` comes back at once (`tok1`), and `0 0 0 0 …` becomes `0 0 0 1 …`
  (`tokZ`); the blank is `0 0 0 0 …`.
- `0 0 1 r`, `0 1 1 r` and `0 0 0 1 r` run `A` on `r`, and on what came back (`A` on the result
  `c` of a return in `C`, on `0 d` for the result `d` of a return in `D`) up to three times in
  all, and come back with a word that is again one of these blocks in front of what `r` became
  (`tok2`, `tok10`, `tok3`).
So call `Orb N x` "the next `N` excursions of `A` from `x` are defined", where after a return in
`C` with `0 v` the next is on `0 v` or on `v`, and after a return in `D` with `d` on `d` or on
`0 d`: those are the words a later excursion of a parent can hand to `A` here. A block word
uses at most three excursions of its tail per excursion of its own (`tokens`), so the orbit of
every word is defined for every length once the orbits of shorter words are (`orbit`, induction
on the length). The blank is the one word that is its own tail: its orbit stays among words
`0 0 0 1 …` and `0 0 1 …` over the blank, comes back in `C` every time, and uses one excursion of
the tail per excursion (`blank_orbit`, induction on the number of excursions).

The theorems use `propext` and `Quot.sound` at most.
-/

namespace Decidability.M4N2.Heavy.H40

open Utmost Wall

/-- Standard-format TM (4, 2): `1RB---_0RC1RC_1LD0RA_0LC0LD`, #40 reflected -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 0, 1 => .halt
  | 1, 0 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨0, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | _, _ => .halt

/-- The closed set: `C` or `D` on a blank with a blank left half (two left classes, blank and
    not; one right class). -/
def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 2 1 [0, 1, 1, 1] [0, 0] 80

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

theorem cond : LowCell.Cond machine := by decide

theorem hwf : machineClosed.wellFormed 2 = true := Mitm.wellFormed_of_check machineClosed_check

abbrev sA : Fin 4 := 0
abbrev sB : Fin 4 := 1
abbrev sC : Fin 4 := 2
abbrev sD : Fin 4 := 3

/-- `C` and `D` on a blank with nothing to their left are in the closed set, whatever lies to
    their right. -/
theorem closed_CD (q : Fin 4) (hq : q = sC ∨ q = sD) (r : List (Fin 2)) :
    Rank.settled machineClosed (.running q ⟨[], blank 2, r⟩ : Config 4 2) = true := by
  obtain ⟨_, hR, _, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have hr : machineClosed.classR r < 1 := machineClosed.classR_lt hR hdR r
  have key : ∀ c : Fin 1, machineClosed.nonhalt 0 2 0 c.val = true ∧
      machineClosed.nonhalt 0 3 0 c.val = true := by decide +kernel
  rcases hq with rfl | rfl
  · exact (key ⟨_, hr⟩).1
  · exact (key ⟨_, hr⟩).2

/-- Off the left end, every state a move to the left enters settles. -/
theorem walkers (q : Fin 4) (r : List (Fin 2)) (h : StepPotential.Entered machine q) :
    Rank.Reaches machine (Rank.settled machineClosed) (.running q ⟨[], blank 2, r⟩) := by
  have hA : ¬ StepPotential.Entered machine sA := by decide
  have hB : ¬ StepPotential.Entered machine sB := by decide
  match q, h with
  | ⟨0, _⟩, h => exact absurd h hA
  | ⟨1, _⟩, h => exact absurd h hB
  | ⟨2, _⟩, _ => exact ⟨0, closed_CD sC (Or.inl rfl) r⟩
  | ⟨3, _⟩, _ => exact ⟨0, closed_CD sD (Or.inr rfl) r⟩

/-! ## Excursions -/

abbrev Sym := Fin 2

/-- The head of a half-tape, blank beyond its end. -/
def hd0 (l : List Sym) : Sym := l.headD (blank 2)

theorem sym_cases (x : Sym) : x = 0 ∨ x = 1 := by
  revert x; decide

/-- `X` on the first cell of `u`, whatever lies left, comes back one cell left in `s`, with `u'`
    from its old cell on. -/
def Ret (X : Fin 4) (u : List Sym) (s : Fin 4) (u' : List Sym) : Prop :=
  ∀ (l : List Sym) (p : Int), RP machine X p ⟨l, hd0 u, u.tail⟩ s (p - 1) ⟨l.tail, hd0 l, u'⟩

/-- `X` on the first cell of `u` halts before it comes back. -/
def Hlt (X : Fin 4) (u : List Sym) : Prop :=
  ∀ (l : List Sym) (p : Int), HP machine X p ⟨l, hd0 u, u.tail⟩

/-- Leave to the left at once. -/
theorem ret_L {X s : Fin 4} {x z : Sym} {u : List Sym} (hx : hd0 u = x)
    (h : machine.trans X x = .step z .L s) : Ret X u s (z :: u.tail) := by
  intro l p
  rw [hx]
  exact RP.stepL h

/-- Right, an excursion, then left. -/
theorem ret_RL {X X' s s' : Fin 4} {x y z : Sym} {u v : List Sym} (hx : hd0 u = x)
    (h1 : machine.trans X x = .step y .R X') (hs : Ret X' u.tail s v)
    (h2 : machine.trans s y = .step z .L s') : Ret X u s' (z :: v) := by
  intro l p
  rw [hx]
  have hm := hs (y :: l) (p + 1)
  rw [show p + 1 - 1 = p by omega] at hm
  exact (RP.stepR h1).trans (hm.trans (RP.stepL h2))

/-- Right, an excursion, right, an excursion, then left. -/
theorem ret_RRL {X X' X'' s s' s'' : Fin 4} {x y z z' : Sym} {u v v' : List Sym}
    (hx : hd0 u = x) (h1 : machine.trans X x = .step y .R X') (hs : Ret X' u.tail s v)
    (h2 : machine.trans s y = .step z .R X'') (hs' : Ret X'' v s' v')
    (h3 : machine.trans s' z = .step z' .L s'') : Ret X u s'' (z' :: v') := by
  intro l p
  rw [hx]
  have hm := hs (y :: l) (p + 1)
  have hm' := hs' (z :: l) (p + 1)
  rw [show p + 1 - 1 = p by omega] at hm hm'
  exact (RP.stepR h1).trans (hm.trans ((RP.stepR h2).trans (hm'.trans (RP.stepL h3))))

theorem hlt_now {X : Fin 4} {x : Sym} {u : List Sym} (hx : hd0 u = x)
    (h : machine.trans X x = .halt) : Hlt X u := by
  intro l p
  exact HP.of_halt (by rw [show (Tape.mk l (hd0 u) u.tail).head = x from hx]; exact h)

theorem hlt_R {X X' : Fin 4} {x y : Sym} {u : List Sym} (hx : hd0 u = x)
    (h1 : machine.trans X x = .step y .R X') (hs : Hlt X' u.tail) : Hlt X u := by
  intro l p
  rw [hx]
  exact HP.of_RP (RP.stepR h1) (hs (y :: l) (p + 1))

theorem hlt_RR {X X' X'' s : Fin 4} {x y z : Sym} {u v : List Sym} (hx : hd0 u = x)
    (h1 : machine.trans X x = .step y .R X') (hs : Ret X' u.tail s v)
    (h2 : machine.trans s y = .step z .R X'') (hs' : Hlt X'' v) : Hlt X u := by
  intro l p
  rw [hx]
  have hm := hs (y :: l) (p + 1)
  rw [show p + 1 - 1 = p by omega] at hm
  exact HP.of_RP ((RP.stepR h1).trans (hm.trans (RP.stepR h2))) (hs' (z :: l) (p + 1))

/-! ### One cell -/

/-- `C` on a 0 writes a 1 and leaves in `D`. -/
theorem eC0 {u : List Sym} (h : hd0 u = 0) : Ret sC u sD (1 :: u.tail) := ret_L h rfl

/-- `C` on a 1 writes a 0 and runs `A` on what follows. -/
theorem eC1C {u v : List Sym} (h : hd0 u = 1) (hs : Ret sA u.tail sC v) :
    Ret sC u sD (1 :: v) := ret_RL h rfl hs rfl

theorem eC1D {u v : List Sym} (h : hd0 u = 1) (hs : Ret sA u.tail sD v) :
    Ret sC u sC (0 :: v) := ret_RL h rfl hs rfl

theorem hC1 {u : List Sym} (h : hd0 u = 1) (hs : Hlt sA u.tail) : Hlt sC u := hlt_R h rfl hs

/-- `B` keeps its cell and runs `C` on what follows; on a 1, a return in `C` runs `A` there. -/
theorem eB0D {u v : List Sym} (h : hd0 u = 0) (hs : Ret sC u.tail sD v) :
    Ret sB u sC (0 :: v) := ret_RL h rfl hs rfl

theorem eB0C {u v : List Sym} (h : hd0 u = 0) (hs : Ret sC u.tail sC v) :
    Ret sB u sD (1 :: v) := ret_RL h rfl hs rfl

theorem eB1D {u v : List Sym} (h : hd0 u = 1) (hs : Ret sC u.tail sD v) :
    Ret sB u sD (0 :: v) := ret_RL h rfl hs rfl

theorem eB1CC {u v v' : List Sym} (h : hd0 u = 1) (hs : Ret sC u.tail sC v)
    (hs' : Ret sA v sC v') : Ret sB u sD (1 :: v') := ret_RRL h rfl hs rfl hs' rfl

theorem eB1CD {u v v' : List Sym} (h : hd0 u = 1) (hs : Ret sC u.tail sC v)
    (hs' : Ret sA v sD v') : Ret sB u sC (0 :: v') := ret_RRL h rfl hs rfl hs' rfl

theorem hB {u : List Sym} (hs : Hlt sC u.tail) : Hlt sB u := by
  rcases sym_cases (hd0 u) with h | h
  · exact hlt_R h rfl hs
  · exact hlt_R h rfl hs

theorem hB1C {u v : List Sym} (h : hd0 u = 1) (hs : Ret sC u.tail sC v) (hs' : Hlt sA v) :
    Hlt sB u := hlt_RR h rfl hs rfl hs'

/-- `A` on a 0 writes a 1 and runs `B` on what follows; a return in `C` runs `A` there. -/
theorem eA0D {u v : List Sym} (h : hd0 u = 0) (hs : Ret sB u.tail sD v) :
    Ret sA u sD (0 :: v) := ret_RL h rfl hs rfl

theorem eA0CC {u v v' : List Sym} (h : hd0 u = 0) (hs : Ret sB u.tail sC v)
    (hs' : Ret sA v sC v') : Ret sA u sD (1 :: v') := ret_RRL h rfl hs rfl hs' rfl

theorem eA0CD {u v v' : List Sym} (h : hd0 u = 0) (hs : Ret sB u.tail sC v)
    (hs' : Ret sA v sD v') : Ret sA u sC (0 :: v') := ret_RRL h rfl hs rfl hs' rfl

theorem hA1 {u : List Sym} (h : hd0 u = 1) : Hlt sA u := hlt_now h rfl

theorem hA0 {u : List Sym} (h : hd0 u = 0) (hs : Hlt sB u.tail) : Hlt sA u := hlt_R h rfl hs

theorem hA0C {u v : List Sym} (h : hd0 u = 0) (hs : Ret sB u.tail sC v) (hs' : Hlt sA v) :
    Hlt sA u := hlt_RR h rfl hs rfl hs'

/-! ### Blocks -/

/-- `0 0 0 1 r`. -/
def t3 (r : List Sym) : List Sym := 0 :: 0 :: 0 :: 1 :: r

/-- `0 0 1 r`. -/
def t2 (r : List Sym) : List Sym := 0 :: 0 :: 1 :: r

/-- `0 1 1 r`. -/
def t10 (r : List Sym) : List Sym := 0 :: 1 :: 1 :: r

/-- `0 1 0 …` comes back at once, as `0 0 1 …`. -/
theorem tok1 {y : List Sym} (h : hd0 y = 0) : Ret sA (0 :: 1 :: y) sD (t2 y.tail) :=
  eA0D rfl (eB1D rfl (eC0 h))

/-- `0 0 0 0 …` becomes `0 0 0 1 …`. -/
theorem tokZ {x : List Sym} (h0 : hd0 x = 0) (h1 : hd0 x.tail = 0) (h2 : hd0 x.tail.tail = 0)
    (h3 : hd0 x.tail.tail.tail = 0) : Ret sA x sC (t3 x.tail.tail.tail.tail) :=
  eA0CD h0 (eB0D h1 (eC0 h2)) (tok1 h3)

/-- The blank comes back as `0 0 0 1`. -/
theorem tokBlank : Ret sA [] sC (t3 []) := tokZ rfl rfl rfl rfl

/-! `0 1 1 r`: `A` on `r`, then on what came back. -/

theorem tok10_C {r v : List Sym} (hs : Ret sA r sC v) : Ret sA (t10 r) sD (t2 v) :=
  eA0D rfl (eB1D rfl (eC1C rfl hs))

theorem tok10_DC {r d w : List Sym} (hs : Ret sA r sD d) (hw : Ret sA (0 :: d) sC w) :
    Ret sA (t10 r) sD (0 :: 1 :: w) :=
  eA0D rfl (eB1CC rfl (eC1D rfl hs) hw)

theorem tok10_DDC {r d d' z : List Sym} (hs : Ret sA r sD d) (hw : Ret sA (0 :: d) sD d')
    (hz : Ret sA (0 :: d') sC z) : Ret sA (t10 r) sD (1 :: z) :=
  eA0CC rfl (eB1CD rfl (eC1D rfl hs) hw) hz

theorem tok10_DDD {r d d' z : List Sym} (hs : Ret sA r sD d) (hw : Ret sA (0 :: d) sD d')
    (hz : Ret sA (0 :: d') sD z) : Ret sA (t10 r) sC (0 :: z) :=
  eA0CD rfl (eB1CD rfl (eC1D rfl hs) hw) hz

theorem tok10_H {r : List Sym} (hs : Hlt sA r) : Hlt sA (t10 r) :=
  hA0 rfl (hB (hC1 rfl hs))

theorem tok10_DH {r d : List Sym} (hs : Ret sA r sD d) (hw : Hlt sA (0 :: d)) :
    Hlt sA (t10 r) :=
  hA0 rfl (hB1C rfl (eC1D rfl hs) hw)

theorem tok10_DDH {r d d' : List Sym} (hs : Ret sA r sD d) (hw : Ret sA (0 :: d) sD d')
    (hz : Hlt sA (0 :: d')) : Hlt sA (t10 r) :=
  hA0C rfl (eB1CD rfl (eC1D rfl hs) hw) hz

/-! `0 0 0 1 r`: `A` on `0 1 1 r` one cell on. -/

/-- The first part of `0 0 0 1 r`: back from the second cell in `C`, then `A` there. -/
theorem tok3_pre (r : List Sym) : Ret sB (t3 r).tail sC (t10 r) :=
  eB0D rfl (eC0 rfl)

theorem tok3_D {r v : List Sym} (hs : Ret sA (t10 r) sD v) : Ret sA (t3 r) sC (0 :: v) :=
  eA0CD rfl (tok3_pre r) hs

theorem tok3_C {r v : List Sym} (hs : Ret sA (t10 r) sC v) : Ret sA (t3 r) sD (1 :: v) :=
  eA0CC rfl (tok3_pre r) hs

theorem tok3_H {r : List Sym} (hs : Hlt sA (t10 r)) : Hlt sA (t3 r) :=
  hA0C rfl (tok3_pre r) hs

/-! `0 0 1 r`: `A` on `r`. -/

theorem tok2_C {r v : List Sym} (hs : Ret sA r sC (0 :: v)) : Ret sA (t2 r) sC (t3 v) :=
  eA0CD rfl (eB0D rfl (eC1C rfl hs)) (tok1 rfl)

theorem tok2_D {r d : List Sym} (hs : Ret sA r sD d) :
    Ret sA (t2 r) sD (0 :: 1 :: 0 :: d) :=
  eA0D rfl (eB0C rfl (eC1D rfl hs))

theorem tok2_H {r : List Sym} (hs : Hlt sA r) : Hlt sA (t2 r) :=
  hA0 rfl (hB (hC1 rfl hs))

/-! ## Orbits -/

/-- `Orb N x`: the next `N` excursions of `A` from `x` are defined (one may halt), where after a
    return in `C` with `0 v` the next is on `0 v` or on `v`, and after a return in `D` with `d`
    on `d` or on `0 d`. -/
inductive Orb : Nat → List Sym → Prop
  | zero (x : List Sym) : Orb 0 x
  | halt (N : Nat) (x : List Sym) : Hlt sA x → Orb (N + 1) x
  | stepC (N : Nat) (x v : List Sym) :
      Ret sA x sC (0 :: v) → Orb N (0 :: v) → Orb N v → Orb (N + 1) x
  | stepD (N : Nat) (x d : List Sym) :
      Ret sA x sD d → Orb N d → Orb N (0 :: d) → Orb (N + 1) x

theorem orb_mono : ∀ (N : Nat) (x : List Sym), Orb (N + 1) x → Orb N x
  | 0, x, _ => Orb.zero x
  | N + 1, x, h => by
    cases h with
    | halt _ _ hh => exact Orb.halt N x hh
    | stepC _ _ v hr h1 h2 => exact Orb.stepC N x v hr (orb_mono N _ h1) (orb_mono N _ h2)
    | stepD _ _ d hr h1 h2 => exact Orb.stepD N x d hr (orb_mono N _ h1) (orb_mono N _ h2)

theorem orb_le {K : Nat} {x : List Sym} : ∀ (j : Nat), Orb (K + j) x → Orb K x
  | 0, h => h
  | j + 1, h => orb_le j (orb_mono _ x (by rw [← Nat.add_assoc] at h; exact h))

theorem orb_of_le {K M : Nat} {x : List Sym} (hKM : K ≤ M) (h : Orb M x) : Orb K x := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hKM
  exact orb_le j h

/-- A word starting with a 1 halts at once. -/
theorem orb_one (N : Nat) (r : List Sym) : Orb N (1 :: r) := by
  cases N with
  | zero => exact Orb.zero _
  | succ N => exact Orb.halt N _ (hA1 rfl)

/-- **The blocks.** A block in front of `r` uses at most three excursions of `r` per excursion of
    its own, and its results are again blocks in front of what `r` became. -/
theorem tokens : ∀ N : Nat,
    (∀ r, Orb (3 * N) r → Orb N (t3 r)) ∧
    (∀ r, Orb (3 * N) r → Orb N (t2 r)) ∧
    (∀ y, hd0 y = 0 → Orb (3 * N) y.tail → Orb N (0 :: 1 :: y)) ∧
    (∀ r, Orb (3 * N) r → Orb N (t10 r))
  | 0 => ⟨fun r _ => Orb.zero _, fun r _ => Orb.zero _, fun y _ _ => Orb.zero _,
      fun r _ => Orb.zero _⟩
  | N + 1 => by
    obtain ⟨I3, I2, I1, I10⟩ := tokens N
    have m2 : ∀ {x : List Sym}, Orb (3 * N + 2) x → Orb (3 * N) x :=
      fun h => orb_of_le (by omega) h
    have m1 : ∀ {x : List Sym}, Orb (3 * N + 1) x → Orb (3 * N) x :=
      fun h => orb_of_le (by omega) h
    have e3 : 3 * (N + 1) = 3 * N + 2 + 1 := by omega
    -- `0 1 0 …`: one step, no excursion of the tail
    have P1 : ∀ y, hd0 y = 0 → Orb (3 * (N + 1)) y.tail → Orb (N + 1) (0 :: 1 :: y) := by
      intro y hy h
      rw [e3] at h
      have h' := m2 (orb_mono _ _ h)
      exact Orb.stepD N _ _ (tok1 hy) (I2 _ h') (I3 _ h')
    -- `0 1 1 r`
    have P10 : ∀ r, Orb (3 * (N + 1)) r → Orb (N + 1) (t10 r) := by
      intro r h
      rw [e3] at h
      cases h with
      | halt _ _ hh => exact Orb.halt N _ (tok10_H hh)
      | stepC _ _ v hr h1 _ =>
        exact Orb.stepD N _ _ (tok10_C hr) (I2 _ (m2 h1)) (I3 _ (m2 h1))
      | stepD _ _ d hr _ h2 =>
        cases h2 with
        | halt _ _ hh => exact Orb.halt N _ (tok10_DH hr hh)
        | stepC _ _ w hw g1 g2 =>
          exact Orb.stepD N _ _ (tok10_DC hr hw) (I1 (0 :: w) rfl (m1 g2)) (I2 _ (m1 g1))
        | stepD _ _ d' hw _ g2 =>
          cases g2 with
          | halt _ _ hh => exact Orb.halt N _ (tok10_DDH hr hw hh)
          | stepC _ _ z hz _ k2 =>
            exact Orb.stepD N _ _ (tok10_DDC hr hw hz) (orb_one N _) (I1 (0 :: z) rfl k2)
          | stepD _ _ z hz k1 k2 =>
            exact Orb.stepC N _ _ (tok10_DDD hr hw hz) (orb_of_le (by omega) k2)
              (orb_of_le (by omega) k1)
    -- `0 0 0 1 r`
    have P3 : ∀ r, Orb (3 * (N + 1)) r → Orb (N + 1) (t3 r) := by
      intro r h
      rw [e3] at h
      cases h with
      | halt _ _ hh => exact Orb.halt N _ (tok3_H (tok10_H hh))
      | stepC _ _ v hr h1 _ =>
        exact Orb.stepC N _ _ (tok3_D (tok10_C hr)) (I3 _ (m2 h1)) (I2 _ (m2 h1))
      | stepD _ _ d hr _ h2 =>
        cases h2 with
        | halt _ _ hh => exact Orb.halt N _ (tok3_H (tok10_DH hr hh))
        | stepC _ _ w hw g1 g2 =>
          exact Orb.stepC N _ _ (tok3_D (tok10_DC hr hw)) (I2 _ (m1 g1)) (I1 (0 :: w) rfl (m1 g2))
        | stepD _ _ d' hw _ g2 =>
          cases g2 with
          | halt _ _ hh => exact Orb.halt N _ (tok3_H (tok10_DDH hr hw hh))
          | stepC _ _ z hz _ k2 =>
            exact Orb.stepC N _ _ (tok3_D (tok10_DDC hr hw hz)) (I1 (0 :: z) rfl k2)
              (orb_one N _)
          | stepD _ _ z hz k1 _ =>
            exact Orb.stepD N _ _ (tok3_C (tok10_DDD hr hw hz)) (orb_one N _)
              (I1 (0 :: z) rfl k1)
    -- `0 0 1 r`
    have P2 : ∀ r, Orb (3 * (N + 1)) r → Orb (N + 1) (t2 r) := by
      intro r h
      rw [e3] at h
      cases h with
      | halt _ _ hh => exact Orb.halt N _ (tok2_H hh)
      | stepC _ _ v hr _ h2 =>
        exact Orb.stepC N _ _ (tok2_C hr) (I3 _ (m2 h2)) (I2 _ (m2 h2))
      | stepD _ _ d hr h1 h2 =>
        exact Orb.stepD N _ _ (tok2_D hr) (I1 (0 :: d) rfl (m2 h1)) (I2 _ (m2 h2))
    exact ⟨P3, P2, P1, P10⟩

/-! ### The blank -/

/-- `OC N x`: the next `N` excursions of `A` from `x` all come back in `C` (on `0 v`, then on
    `0 v` or `v`). -/
inductive OC : Nat → List Sym → Prop
  | zero (x : List Sym) : OC 0 x
  | stepC (N : Nat) (x v : List Sym) :
      Ret sA x sC (0 :: v) → OC N (0 :: v) → OC N v → OC (N + 1) x

theorem orb_of_oc : ∀ (N : Nat) (x : List Sym), OC N x → Orb N x
  | 0, x, _ => Orb.zero x
  | N + 1, x, h => by
    cases h with
    | stepC _ _ v hr h1 h2 => exact Orb.stepC N x v hr (orb_of_oc N _ h1) (orb_of_oc N _ h2)

/-- Over a tail whose excursions all come back in `C`, `0 0 0 1` and `0 0 1` use one excursion of
    the tail per excursion. -/
theorem blank_tokens : ∀ N : Nat,
    (∀ r, OC N r → OC N (t3 r)) ∧ (∀ r, OC N r → OC N (t2 r))
  | 0 => ⟨fun r _ => OC.zero _, fun r _ => OC.zero _⟩
  | N + 1 => by
    obtain ⟨I3, I2⟩ := blank_tokens N
    refine ⟨fun r h => ?_, fun r h => ?_⟩
    · cases h with
      | stepC _ _ v hr h1 _ => exact OC.stepC N _ _ (tok3_D (tok10_C hr)) (I3 _ h1) (I2 _ h1)
    · cases h with
      | stepC _ _ v hr _ h2 => exact OC.stepC N _ _ (tok2_C hr) (I3 _ h2) (I2 _ h2)

/-- The blank word's orbit, for any number of excursions. -/
theorem blank_orbit : ∀ N : Nat, OC N []
  | 0 => OC.zero _
  | N + 1 => OC.stepC N [] _ tokBlank ((blank_tokens N).1 _ (blank_orbit N))
      ((blank_tokens N).2 _ (blank_orbit N))

/-! ### Every word -/

theorem cons_of_hd0 {l : List Sym} {x : Sym} (h : hd0 l = x) (hx : x = 1) : l = x :: l.tail := by
  cases l with
  | nil => subst hx; exact absurd h (by decide)
  | cons a t => exact congrArg (· :: t) h

theorem ne_nil_of_tail {l : List Sym} (h : hd0 l.tail = 1) : l ≠ [] := by
  intro e
  subst e
  exact absurd h (by decide)

theorem cons_hd0 {l : List Sym} (h : l ≠ []) : l = hd0 l :: l.tail := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => rfl

theorem length_tail_lt {l : List Sym} (h : l ≠ []) : l.tail.length < l.length := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => exact Nat.lt_succ_self _

/-- **Every word's orbit is defined for any number of excursions.** -/
theorem orbit : ∀ (n : Nat) (x : List Sym), x.length = n → ∀ N, Orb N x := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro x hn N
    have IH : ∀ y : List Sym, y.length < x.length → ∀ M, Orb M y :=
      fun y hy M => ih _ (by rw [← hn]; exact hy) y rfl M
    rcases sym_cases (hd0 x) with h0 | h0
    · rcases sym_cases (hd0 x.tail) with h1 | h1
      · rcases sym_cases (hd0 x.tail.tail) with h2 | h2
        · rcases sym_cases (hd0 x.tail.tail.tail) with h3 | h3
          · -- `0 0 0 0 …`
            by_cases hx : x = []
            · subst hx
              exact orb_of_oc N [] (blank_orbit N)
            · cases N with
              | zero => exact Orb.zero _
              | succ N =>
                have hlt : x.tail.tail.tail.tail.length < x.length := by
                  have a1 := length_tail_lt hx
                  have a2 := List.length_tail (l := x.tail)
                  have a3 := List.length_tail (l := x.tail.tail)
                  have a4 := List.length_tail (l := x.tail.tail.tail)
                  omega
                have hr := IH _ hlt (3 * N)
                exact Orb.stepC N x _ (tokZ h0 h1 h2 h3) ((tokens N).1 _ hr) ((tokens N).2.1 _ hr)
          · -- `0 0 0 1 r`
            have e3 := cons_of_hd0 h3 rfl
            have hn2 : x.tail.tail ≠ [] := fun e => by rw [e] at h3; exact absurd h3 (by decide)
            have hn1 : x.tail ≠ [] := fun e => by rw [e] at hn2; exact hn2 rfl
            have hn0 : x ≠ [] := fun e => by rw [e] at hn1; exact hn1 rfl
            have ex : x = t3 x.tail.tail.tail.tail := by
              rw [cons_hd0 hn0, h0, cons_hd0 hn1, h1, cons_hd0 hn2, h2, e3]
              rfl
            have hlt : x.tail.tail.tail.tail.length < x.length := by
              have a1 := length_tail_lt hn0
              have a2 := length_tail_lt hn1
              have a3 := length_tail_lt hn2
              have a4 := List.length_tail (l := x.tail.tail.tail)
              omega
            rw [ex]
            exact (tokens N).1 _ (IH _ hlt (3 * N))
        · -- `0 0 1 r`
          have e2 := cons_of_hd0 h2 rfl
          have hn1 : x.tail ≠ [] := ne_nil_of_tail h2
          have hn0 : x ≠ [] := fun e => by rw [e] at hn1; exact hn1 rfl
          have ex : x = t2 x.tail.tail.tail := by
            rw [cons_hd0 hn0, h0, cons_hd0 hn1, h1, e2]
            rfl
          have hlt : x.tail.tail.tail.length < x.length := by
            have a1 := length_tail_lt hn0
            have a2 := length_tail_lt hn1
            have a3 := List.length_tail (l := x.tail.tail)
            omega
          rw [ex]
          exact (tokens N).2.1 _ (IH _ hlt (3 * N))
      · have e1 := cons_of_hd0 h1 rfl
        have hn0 : x ≠ [] := ne_nil_of_tail h1
        have ex1 : x = 0 :: 1 :: x.tail.tail := by
          rw [cons_hd0 hn0, h0, e1]
          rfl
        rcases sym_cases (hd0 x.tail.tail) with h2 | h2
        · -- `0 1 0 …`
          have hlt : x.tail.tail.tail.length < x.length := by
            have a1 := length_tail_lt hn0
            have a2 := List.length_tail (l := x.tail)
            have a3 := List.length_tail (l := x.tail.tail)
            have a4 : x.tail ≠ [] := fun e => by rw [e] at h1; exact absurd h1 (by decide)
            have a5 := length_tail_lt a4
            omega
          rw [ex1]
          exact (tokens N).2.2.1 _ h2 (IH _ hlt (3 * N))
        · -- `0 1 1 r`
          have e2 := cons_of_hd0 h2 rfl
          have hn1 : x.tail ≠ [] := fun e => by rw [e] at h1; exact absurd h1 (by decide)
          have hn2 : x.tail.tail ≠ [] := fun e => by rw [e] at h2; exact absurd h2 (by decide)
          have ex : x = t10 x.tail.tail.tail := by
            rw [ex1, e2]
            rfl
          have hlt : x.tail.tail.tail.length < x.length := by
            have a1 := length_tail_lt hn0
            have a2 := length_tail_lt hn1
            have a3 := length_tail_lt hn2
            omega
          rw [ex]
          exact (tokens N).2.2.2 _ (IH _ hlt (3 * N))
    · -- `1 …`
      have ex := cons_of_hd0 h0 rfl
      rw [ex]
      exact orb_one N _

/-! ### Every excursion -/

/-- `A` on any word halts or comes back, in `C` (with a 0 on its first cell) or in `D`. -/
theorem out_A (u : List Sym) :
    Hlt sA u ∨ (∃ v, Ret sA u sC (0 :: v)) ∨ ∃ d, Ret sA u sD d := by
  have h := orbit _ u rfl 1
  cases h with
  | halt _ _ hh => exact Or.inl hh
  | stepC _ _ v hr _ _ => exact Or.inr (Or.inl ⟨_, hr⟩)
  | stepD _ _ d hr _ _ => exact Or.inr (Or.inr ⟨_, hr⟩)

theorem out_C (u : List Sym) : Hlt sC u ∨ (∃ v, Ret sC u sC v) ∨ ∃ v, Ret sC u sD v := by
  rcases sym_cases (hd0 u) with h | h
  · exact Or.inr (Or.inr ⟨_, eC0 h⟩)
  · rcases out_A u.tail with hh | ⟨v, hv⟩ | ⟨d, hd⟩
    · exact Or.inl (hC1 h hh)
    · exact Or.inr (Or.inr ⟨_, eC1C h hv⟩)
    · exact Or.inr (Or.inl ⟨_, eC1D h hd⟩)

theorem out_B (u : List Sym) : Hlt sB u ∨ ∃ s v, Ret sB u s v := by
  rcases out_C u.tail with hh | ⟨v, hv⟩ | ⟨v, hv⟩
  · exact Or.inl (hB hh)
  · rcases sym_cases (hd0 u) with h | h
    · exact Or.inr ⟨_, _, eB0C h hv⟩
    · rcases out_A v with hh | ⟨v', hv'⟩ | ⟨d, hd⟩
      · exact Or.inl (hB1C h hv hh)
      · exact Or.inr ⟨_, _, eB1CC h hv hv'⟩
      · exact Or.inr ⟨_, _, eB1CD h hv hd⟩
  · rcases sym_cases (hd0 u) with h | h
    · exact Or.inr ⟨_, _, eB0D h hv⟩
    · exact Or.inr ⟨_, _, eB1D h hv⟩

/-- From every state a right move enters, on any tape, the run halts or comes back left of its
    start. -/
theorem exc (q : Fin 4) (p : Int) (t : Tape 2) (hq : HeavyReturn.EnteredR machine q) :
    ∃ k, PConf.halting machine (PConf.iter machine k (PConf.ofTape q p t)) ∨
      (PConf.iter machine k (PConf.ofTape q p t)).p < p := by
  obtain ⟨l, x, r⟩ := t
  have hD : ¬ HeavyReturn.EnteredR machine sD := by decide
  have ret : ∀ {X s : Fin 4} {v : List Sym}, Ret X (x :: r) s v →
      ∃ k, PConf.halting machine (PConf.iter machine k (PConf.ofTape X p ⟨l, x, r⟩)) ∨
        (PConf.iter machine k (PConf.ofTape X p ⟨l, x, r⟩)).p < p :=
    fun h => exc_of_RP (h l p)
  have hlt : ∀ {X : Fin 4}, Hlt X (x :: r) →
      ∃ k, PConf.halting machine (PConf.iter machine k (PConf.ofTape X p ⟨l, x, r⟩)) ∨
        (PConf.iter machine k (PConf.ofTape X p ⟨l, x, r⟩)).p < p :=
    fun h => exc_of_HP (h l p)
  match q, hq with
  | ⟨0, _⟩, _ =>
    rcases out_A (x :: r) with h | ⟨_, h⟩ | ⟨_, h⟩
    · exact hlt h
    · exact ret h
    · exact ret h
  | ⟨1, _⟩, _ =>
    rcases out_B (x :: r) with h | ⟨_, _, h⟩
    · exact hlt h
    · exact ret h
  | ⟨2, _⟩, _ =>
    rcases out_C (x :: r) with h | ⟨_, h⟩ | ⟨_, h⟩
    · exact hlt h
    · exact ret h
    · exact ret h
  | ⟨3, _⟩, hq => exact absurd hq hD

/-! ## The decider -/

/-- From `(q, t)` with the head on cell `0`: until the run settles or leaves the tape's left end,
    whenever the head is right of the tape's right end `P` it comes back to `≤ P`. -/
def Returns (q : Fin 4) (t : Tape 2) : Prop :=
  ∀ i,
    (∀ j, j ≤ i → Rank.settled machineClosed (run machine j (.running q t)) = false) →
    (∀ j, j ≤ i → 0 - ((t.left.length : Nat) : Int) ≤
      (PConf.iter machine j (PConf.ofTape q 0 t)).p) →
    ((t.right.length : Nat) : Int) < (PConf.iter machine i (PConf.ofTape q 0 t)).p →
    ∃ k, i < k ∧ (Rank.settled machineClosed (run machine k (.running q t)) = true ∨
      (PConf.iter machine k (PConf.ofTape q 0 t)).p ≤ ((t.right.length : Nat) : Int))

theorem returns (q : Fin 4) (t : Tape 2) : Returns q t :=
  hret_of_exc exc (by omega)

/-- Every configuration of the reflected table halts or enters the closed set. -/
theorem reaches : ∀ c, Rank.Reaches machine (Rank.settled machineClosed) c
  | .halted _ => ⟨0, rfl⟩
  | .running q t => HeavyReturn.reaches_left_walk (StepPotential.valid_of_cond cond) hwf walkers
      (p := 0) (P := ((t.right.length : Nat) : Int)) (returns q t)

/-- Run the reflected table, on the reflected tape, until it halts or enters the closed set. -/
def decider : Fin 4 → Tape 2 → Bool :=
  fun q t => Rank.decideOfReaches machineClosed machine reaches q t.reflect

/-- The reflected table halts from a configuration exactly when the simulation says so. -/
theorem decided_table :
    MachineDecidedBy machine (Rank.decideOfReaches machineClosed machine reaches) :=
  machineDecidedBy_of_reaches machineClosed_check _

/-- `machine` turned around is the table of code 4,108,644,056, the hole's code in
    `decidability/data/4x2-holes.tsv`. -/
theorem code_eq : machine.reflect.code = 4108644056 := by decide +kernel

/-- `1LB---_0LC1LC_1RD0LA_0RC0RD` halts from a configuration exactly when `decider` says so. -/
theorem decided : MachineDecidedBy (TM.ofCode 4 2 4108644056) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_reflect decided_table

end Decidability.M4N2.Heavy.H40
