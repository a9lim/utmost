import Utmost.HeavyReturn
import Decidability.M4N2.Heavy.Wall
import Utmost.Cell

/-!
# `0LA1LB_1LA0RC_0RD1RC_0RB---` (#44): decided by simulation, every excursion comes back

A hole of `(4, 2)` (`decidability/data/4x2-holes.tsv`, code 665,121,464). `A`: 0 → 0LA, 1 → 1LB.
`B`: 0 → 1LA, 1 → 0RC. `C`: 0 → 0RD, 1 → 1RC. `D`: 0 → 0RB, 1 halts.

**The proof.** `Utmost.HeavyReturn.reaches_left_walk` with the low-cell certificate (`cond`), the
walkers off the left end (`A` on a blank with nothing to its left walks off for ever, which is the
whole closed set `machineClosed`, and `B` gets there in one step), and `Returns`, which follows
from `exc` by `Wall.hret_of_exc`: from `B`, `C` or `D` (the states a right move enters) on any
tape, the run halts or comes back left of its start. So every run halts or reaches the walker,
and simulation until then decides the machine (`decided`).

**Why every excursion comes back** (`decidability/targets/4x2-steppot.md` §8.3). Write `Ret X u s
u'` for "`X` on the first cell of `u`, whatever lies to the left, comes back one cell left in `s`
with `u'` from its old cell on", and `Hlt X u` for a halt in that excursion. Then
- `B` on a 0 comes back at once; `B` on a 1 is `C` one cell further (`eB1`); `D` on a 1 halts and
  `D` on a 0 is `B` one cell further (`eD0`); so everything rests on `C`.
- `C` reads tokens: `0 1` halts (`tokH`), `0 0 0` becomes `0 0 1` (`tokZ`), and `0 0 1` runs `C`
  on what follows and puts the flag it came back with in place of the `1` (`tokO`). A word that
  starts with a 0 stays so, and `C` on it comes back in `A`.
- On `1^k r`, `r` starting with a 0, `C` comes back in `A` or `B` as `k` is even or odd, with
  `1^k` in front of the word `r` becomes after `Nk k` (= `2^⌊k/2⌋`) of its own excursions in `C`
  (`ones_law`, by induction on `k`: `C` on a 1 runs `C` on the rest, and once more on the result
  when that came back in `B`).
So a word is a counter: a token `0 0 x` followed by `1^k` is a digit, a step on it with `x = 1`
carries `Nk k` steps into the next one, and the blank beyond the word is a binary counter. That
the orbit of every word starting with a 0 is defined for any number of steps (`orbit`, with
halting allowed) is an induction on the word's length (`orbit_token`: the steps of a token word
use at most `N · Nk k` steps of its tail) and, for the blank word, on the number of steps
(`orbit_blank`: `N` steps carry `⌊N/2⌋`).

The theorems use `propext` and `Quot.sound` at most.
-/

namespace Decidability.M4N2.Heavy.H44

open Utmost Wall

/-- Standard-format TM (4, 2): `0LA1LB_1LA0RC_0RD1RC_0RB---` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 3, 1 => .halt
  | _, _ => .halt

/-- The closed set: `A` on a blank with a blank left half (two left classes, blank and not; one
    right class). -/
def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 2 1 [0, 1, 1, 1] [0, 0] 1

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

theorem cond : LowCell.Cond machine := by decide

theorem hwf : machineClosed.wellFormed 2 = true := Mitm.wellFormed_of_check machineClosed_check

abbrev sA : Fin 4 := 0
abbrev sB : Fin 4 := 1
abbrev sC : Fin 4 := 2
abbrev sD : Fin 4 := 3

/-- `A` on a blank with nothing to its left is in the closed set, whatever lies to its right. -/
theorem closed_A (r : List (Fin 2)) :
    Rank.settled machineClosed (.running sA ⟨[], blank 2, r⟩ : Config 4 2) = true := by
  obtain ⟨_, hR, _, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have hr : machineClosed.classR r < 1 := machineClosed.classR_lt hR hdR r
  have key : ∀ c : Fin 1, machineClosed.nonhalt 0 0 0 c.val = true := by decide +kernel
  exact key ⟨_, hr⟩

/-- Off the left end, every state a move to the left enters settles. -/
theorem walkers (q : Fin 4) (r : List (Fin 2)) (h : StepPotential.Entered machine q) :
    Rank.Reaches machine (Rank.settled machineClosed) (.running q ⟨[], blank 2, r⟩) := by
  have hC : ¬ StepPotential.Entered machine sC := by decide
  have hD : ¬ StepPotential.Entered machine sD := by decide
  match q, h with
  | ⟨0, _⟩, _ => exact ⟨0, closed_A r⟩
  | ⟨1, _⟩, _ => exact ⟨1, closed_A (1 :: r)⟩
  | ⟨2, _⟩, h => exact absurd h hC
  | ⟨3, _⟩, h => exact absurd h hD

/-! ## Excursions -/

abbrev Sym := Fin 2

/-- The head of a half-tape, blank beyond its end. -/
def hd0 (l : List Sym) : Sym := l.headD (blank 2)

theorem sym_cases (x : Sym) : x = 0 ∨ x = 1 := by
  revert x; decide

theorem hd0_nil : hd0 [] = 0 := rfl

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

/-! ### Flags -/

/-- The state an excursion in `C` comes back in: `B` for `true`, `A` for `false`. -/
def st : Bool → Fin 4
  | true => sB
  | false => sA

/-- The bit `B` writes on a 0 (1) and `A` keeps on it (0). -/
def bitOf : Bool → Sym
  | true => 1
  | false => 0

/-! ### The states other than `C` -/

theorem eB0 {u : List Sym} (h : hd0 u = 0) : Ret sB u sA (1 :: u.tail) := ret_L h rfl

theorem eB1 {u v : List Sym} {b : Bool} (h : hd0 u = 1) (hs : Ret sC u.tail (st b) v) :
    Ret sB u sA (bitOf b :: v) := by
  cases b
  · exact ret_RL h rfl hs rfl
  · exact ret_RL h rfl hs rfl

theorem hB1 {u : List Sym} (h : hd0 u = 1) (hs : Hlt sC u.tail) : Hlt sB u := hlt_R h rfl hs

theorem eD0 {u v : List Sym} (h : hd0 u = 0) (hs : Ret sB u.tail sA v) :
    Ret sD u sA (0 :: v) := ret_RL h rfl hs rfl

theorem hD0 {u : List Sym} (h : hd0 u = 0) (hs : Hlt sB u.tail) : Hlt sD u := hlt_R h rfl hs

theorem hD1 {u : List Sym} (h : hd0 u = 1) : Hlt sD u := hlt_now h rfl

/-! ### `C` -/

theorem eC0 {u v : List Sym} (h : hd0 u = 0) (hs : Ret sD u.tail sA v) :
    Ret sC u sA (0 :: v) := ret_RL h rfl hs rfl

theorem hC0 {u : List Sym} (h : hd0 u = 0) (hs : Hlt sD u.tail) : Hlt sC u := hlt_R h rfl hs

theorem eC1A {u v : List Sym} (h : hd0 u = 1) (hs : Ret sC u.tail sA v) :
    Ret sC u sB (1 :: v) := ret_RL h rfl hs rfl

theorem eC1B {u v v' : List Sym} {b : Bool} (h : hd0 u = 1) (hs : Ret sC u.tail sB v)
    (hs' : Ret sC v (st b) v') : Ret sC u sA (bitOf b :: v') := by
  cases b
  · exact ret_RRL h rfl hs rfl hs' rfl
  · exact ret_RRL h rfl hs rfl hs' rfl

theorem hC1 {u : List Sym} (h : hd0 u = 1) (hs : Hlt sC u.tail) : Hlt sC u := hlt_R h rfl hs

theorem hC1B {u v : List Sym} (h : hd0 u = 1) (hs : Ret sC u.tail sB v) (hs' : Hlt sC v) :
    Hlt sC u := hlt_RR h rfl hs rfl hs'

/-! ### Tokens -/

/-- The cells after the first three. -/
def tl3 (r : List Sym) : List Sym := r.tail.tail.tail

/-- `0 1` halts. -/
theorem tokH {r : List Sym} (h0 : hd0 r = 0) (h1 : hd0 r.tail = 1) : Hlt sC r :=
  hC0 h0 (hD1 h1)

/-- `0 0 0` becomes `0 0 1`. -/
theorem tokZ {r : List Sym} (h0 : hd0 r = 0) (h1 : hd0 r.tail = 0) (h2 : hd0 r.tail.tail = 0) :
    Ret sC r sA (0 :: 0 :: 1 :: tl3 r) :=
  eC0 h0 (eD0 h1 (eB0 h2))

/-- `0 0 1` runs `C` on what follows and keeps the flag it comes back with. -/
theorem tokO {r v : List Sym} {b : Bool} (h0 : hd0 r = 0) (h1 : hd0 r.tail = 0)
    (h2 : hd0 r.tail.tail = 1) (hs : Ret sC (tl3 r) (st b) v) :
    Ret sC r sA (0 :: 0 :: bitOf b :: v) :=
  eC0 h0 (eD0 h1 (eB1 h2 hs))

theorem tokO_h {r : List Sym} (h0 : hd0 r = 0) (h1 : hd0 r.tail = 0)
    (h2 : hd0 r.tail.tail = 1) (hs : Hlt sC (tl3 r)) : Hlt sC r :=
  hC0 h0 (hD0 h1 (hB1 h2 hs))

/-! ## Orbits -/

/-- `Adv N r o`: `N` successive excursions in `C` from `r`, each coming back in `A` with a word
    that starts with a 0, end at `some r'`; or one of them halts (`none`). -/
inductive Adv : Nat → List Sym → Option (List Sym) → Prop
  | zero (r : List Sym) : Adv 0 r (some r)
  | halt (N : Nat) (r : List Sym) : Hlt sC r → Adv (N + 1) r none
  | step (N : Nat) (r r' : List Sym) (o : Option (List Sym)) :
      Ret sC r sA r' → hd0 r' = 0 → Adv N r' o → Adv (N + 1) r o

theorem adv_halt_any {r : List Sym} (h : Hlt sC r) : ∀ N, ∃ o, Adv N r o
  | 0 => ⟨_, Adv.zero r⟩
  | N + 1 => ⟨_, Adv.halt N r h⟩

theorem adv_split : ∀ (a b : Nat) (r : List Sym) (o : Option (List Sym)), Adv (a + b) r o →
    ∃ o₁, Adv a r o₁ ∧ (∀ r₁, o₁ = some r₁ → Adv b r₁ o) ∧ (o₁ = none → o = none)
  | 0, b, r, o, h => by
    refine ⟨some r, Adv.zero r, fun r₁ e => ?_, fun e => by cases e⟩
    cases e
    rw [Nat.zero_add] at h
    exact h
  | a + 1, b, r, o, h => by
    rw [show a + 1 + b = (a + b) + 1 by omega] at h
    cases h with
    | halt _ _ hh => exact ⟨none, Adv.halt a r hh, (fun _ e => by cases e), fun _ => rfl⟩
    | step _ _ r' _ hr hd ha =>
      obtain ⟨o₁, h1, h2, h3⟩ := adv_split a b r' o ha
      exact ⟨o₁, Adv.step a r r' o₁ hr hd h1, h2, h3⟩

theorem adv_hd : ∀ {N : Nat} {r r' : List Sym}, Adv N r (some r') → hd0 r = 0 → hd0 r' = 0
  | _, _, _, Adv.zero _, h => h
  | _, _, _, Adv.step _ _ _ _ _ hd ha, _ => adv_hd ha hd

/-! ### A run of 1s in front -/

/-- Whether `C` on `1^k r` comes back in `B`. -/
def fl : Nat → Bool
  | 0 => false
  | k + 1 => !(fl k)

/-- How many excursions of the word behind `1^k` one excursion on `1^k r` makes: `2^⌊k/2⌋`. -/
def Nk : Nat → Nat
  | 0 => 1
  | k + 1 => match fl k with
    | true => Nk k + Nk k
    | false => Nk k

/-- **`C` on `1^k r`**, `r` starting with a 0: `Nk k` excursions of `r`, behind the 1s. -/
theorem ones_law : ∀ (k : Nat) (r : List Sym) (o : Option (List Sym)), hd0 r = 0 →
    Adv (Nk k) r o →
    (∀ r', o = some r' →
      Ret sC (List.replicate k 1 ++ r) (st (fl k)) (List.replicate k 1 ++ r')) ∧
    (o = none → Hlt sC (List.replicate k 1 ++ r))
  | 0, r, o, _, h => by
    cases h with
    | halt _ _ hh => exact ⟨(fun _ e => by cases e), fun _ => hh⟩
    | step _ _ r' _ hr _ ha =>
      cases ha
      exact ⟨(fun r'' e => by cases e; exact hr), fun e => by cases e⟩
  | k + 1, r, o, hr0, h => by
    have hu : hd0 (List.replicate (k + 1) 1 ++ r) = 1 := rfl
    have ht : (List.replicate (k + 1) (1 : Sym) ++ r).tail = List.replicate k 1 ++ r := rfl
    cases hf : fl k with
    | false =>
      have hN : Nk (k + 1) = Nk k := by simp only [Nk, hf]
      have hfl : fl (k + 1) = true := by simp only [fl, hf]; rfl
      rw [hN] at h
      obtain ⟨ih1, ih2⟩ := ones_law k r o hr0 h
      rw [hf] at ih1
      refine ⟨fun r' e => ?_, fun e => ?_⟩
      · rw [hfl]
        have := eC1A hu (by rw [ht]; exact ih1 r' e)
        exact this
      · exact hC1 hu (by rw [ht]; exact ih2 e)
    | true =>
      have hN : Nk (k + 1) = Nk k + Nk k := by simp only [Nk, hf]
      have hfl : fl (k + 1) = false := by simp only [fl, hf]; rfl
      rw [hN] at h
      obtain ⟨o₁, h1, h2, h3⟩ := adv_split (Nk k) (Nk k) r o h
      obtain ⟨ia1, ia2⟩ := ones_law k r o₁ hr0 h1
      rw [hf] at ia1
      cases o₁ with
      | none =>
        have e := h3 rfl
        refine ⟨(fun r' e' => by rw [e] at e'; cases e'), fun _ => ?_⟩
        exact hC1 hu (by rw [ht]; exact ia2 rfl)
      | some r₁ =>
        have hr₁ : hd0 r₁ = 0 := adv_hd h1 hr0
        have hA := ia1 r₁ rfl
        obtain ⟨ib1, ib2⟩ := ones_law k r₁ o hr₁ (h2 r₁ rfl)
        rw [hf] at ib1
        refine ⟨fun r' e => ?_, fun e => ?_⟩
        · rw [hfl]
          have := eC1B (b := true) hu (by rw [ht]; exact hA) (ib1 r' e)
          exact this
        · exact hC1B hu (by rw [ht]; exact hA) (ib2 e)

/-! ### The orbit of a token word -/

/-- `N` steps of a word `0 0 x 1^k w` use at most `N · Nk k` steps of `w`. -/
theorem orbit_token (k : Nat) : ∀ (N : Nat) (r w : List Sym), hd0 r = 0 → hd0 r.tail = 0 →
    tl3 r = List.replicate k 1 ++ w → hd0 w = 0 → (∃ o, Adv (N * Nk k) w o) →
    ∃ o', Adv N r o'
  | 0, r, _, _, _, _, _, _ => ⟨_, Adv.zero r⟩
  | N + 1, r, w, h0, h1, ht, hw, ⟨o, ho⟩ => by
    rcases sym_cases (hd0 r.tail.tail) with h2 | h2
    · -- `0 0 0`: no step of `w`
      have hZ := tokZ h0 h1 h2
      rw [Nat.succ_mul] at ho
      obtain ⟨o₁, h1', _, _⟩ := adv_split (N * Nk k) (Nk k) w o ho
      obtain ⟨o', h'⟩ := orbit_token k N (0 :: 0 :: 1 :: tl3 r) w rfl rfl ht hw ⟨o₁, h1'⟩
      exact ⟨o', Adv.step N r _ o' hZ rfl h'⟩
    · -- `0 0 1`: one excursion of `1^k w`
      rw [Nat.succ_mul, Nat.add_comm] at ho
      obtain ⟨o₁, ha, hb, hc⟩ := adv_split (Nk k) (N * Nk k) w o ho
      obtain ⟨i1, i2⟩ := ones_law k w o₁ hw ha
      cases o₁ with
      | none =>
        exact adv_halt_any (tokO_h h0 h1 h2 (by rw [ht]; exact i2 rfl)) (N + 1)
      | some w₁ =>
        have hO := tokO h0 h1 h2 (by rw [ht]; exact i1 w₁ rfl)
        obtain ⟨o', h'⟩ := orbit_token k N (0 :: 0 :: bitOf (fl k) :: List.replicate k 1 ++ w₁)
          w₁ rfl rfl rfl (adv_hd ha hw) ⟨o, hb w₁ rfl⟩
        exact ⟨o', Adv.step N r _ o' hO rfl h'⟩

/-- With nothing behind the token (`k = 0`), its steps alternate `0 0 0` and `0 0 1`, and `N`
    of them use `⌊N/2⌋` (from `0 0 0`) or `⌊(N+1)/2⌋` (from `0 0 1`) steps of what follows. -/
theorem orbit_bin : ∀ N : Nat,
    (∀ r w, hd0 r = 0 → hd0 r.tail = 0 → hd0 r.tail.tail = 0 → tl3 r = w → hd0 w = 0 →
      (∃ o, Adv (N / 2) w o) → ∃ o', Adv N r o') ∧
    (∀ r w, hd0 r = 0 → hd0 r.tail = 0 → hd0 r.tail.tail = 1 → tl3 r = w → hd0 w = 0 →
      (∃ o, Adv ((N + 1) / 2) w o) → ∃ o', Adv N r o')
  | 0 => ⟨fun r _ _ _ _ _ _ _ => ⟨_, Adv.zero r⟩, fun r _ _ _ _ _ _ _ => ⟨_, Adv.zero r⟩⟩
  | N + 1 => by
    obtain ⟨ihZ, ihO⟩ := orbit_bin N
    refine ⟨fun r w h0 h1 h2 ht hw ho => ?_, fun r w h0 h1 h2 ht hw ⟨o, ho⟩ => ?_⟩
    · have hZ := tokZ h0 h1 h2
      obtain ⟨o', h'⟩ := ihO (0 :: 0 :: 1 :: tl3 r) w rfl rfl rfl ht hw ho
      exact ⟨o', Adv.step N r _ o' hZ rfl h'⟩
    · rw [show (N + 1 + 1) / 2 = 1 + N / 2 by omega] at ho
      obtain ⟨o₁, ha, hb, _⟩ := adv_split 1 (N / 2) w o ho
      have i := ones_law 0 w o₁ hw ha
      cases o₁ with
      | none =>
        exact adv_halt_any (tokO_h h0 h1 h2 (by rw [ht]; exact i.2 rfl)) (N + 1)
      | some w₁ =>
        have hO := tokO (b := false) h0 h1 h2 (by rw [ht]; exact i.1 w₁ rfl)
        obtain ⟨o', h'⟩ := ihZ (0 :: 0 :: 0 :: w₁) w₁ rfl rfl rfl rfl (adv_hd ha hw)
          ⟨o, hb w₁ rfl⟩
        exact ⟨o', Adv.step N r _ o' hO rfl h'⟩

/-- The blank word's orbit, for any number of steps. -/
theorem orbit_blank : ∀ N : Nat, ∃ o, Adv N [] o := by
  intro N
  induction N using Nat.strongRecOn with
  | _ N ih =>
    cases N with
    | zero => exact ⟨_, Adv.zero []⟩
    | succ N =>
      exact (orbit_bin (N + 1)).1 [] [] rfl rfl rfl rfl rfl (ih _ (by omega))

/-! ### Leading 1s -/

/-- The number of leading 1s of a word, and what follows them. -/
def ones : List Sym → Nat × List Sym
  | [] => (0, [])
  | x :: xs => match x with
    | ⟨1, _⟩ => ((ones xs).1 + 1, (ones xs).2)
    | ⟨0, h⟩ => (0, ⟨0, h⟩ :: xs)

theorem ones_spec : ∀ u : List Sym, u = List.replicate (ones u).1 1 ++ (ones u).2 ∧
    hd0 (ones u).2 = 0 ∧ (ones u).2.length ≤ u.length
  | [] => ⟨rfl, rfl, Nat.le_refl _⟩
  | ⟨0, _⟩ :: xs => ⟨rfl, rfl, Nat.le_refl _⟩
  | ⟨1, _⟩ :: xs => by
    obtain ⟨e, h, hl⟩ := ones_spec xs
    refine ⟨?_, h, ?_⟩
    · show _ = (1 : Sym) :: (List.replicate (ones xs).1 1 ++ (ones xs).2)
      rw [← e]
      rfl
    · show (ones xs).2.length ≤ xs.length + 1
      omega

theorem tl3_length (r : List Sym) (h : r ≠ []) : (tl3 r).length < r.length := by
  cases r with
  | nil => exact absurd rfl h
  | cons x xs =>
    show xs.tail.tail.length < xs.length + 1
    have e1 := List.length_tail (l := xs)
    have e2 := List.length_tail (l := xs.tail)
    omega

/-- **Every word starting with a 0 has an orbit of any length** (halts allowed). -/
theorem orbit : ∀ (n : Nat) (r : List Sym), r.length = n → hd0 r = 0 → ∀ N, ∃ o, Adv N r o := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro r hn h0 N
    cases r with
    | nil => exact orbit_blank N
    | cons x xs =>
      rcases sym_cases (hd0 (x :: xs).tail) with h1 | h1
      · obtain ⟨e, hw, hl⟩ := ones_spec (tl3 (x :: xs))
        have hlt := tl3_length (x :: xs) (fun e => by cases e)
        exact orbit_token (ones (tl3 (x :: xs))).1 N (x :: xs) _ h0 h1 e hw
          (ih _ (by rw [← hn]; omega) _ rfl hw _)
      · exact adv_halt_any (tokH h0 h1) N

/-! ### Every excursion -/

theorem out_C (u : List Sym) : Hlt sC u ∨ ∃ b v, Ret sC u (st b) v := by
  obtain ⟨e, hw, _⟩ := ones_spec u
  obtain ⟨o, ho⟩ := orbit _ _ rfl hw (Nk (ones u).1)
  obtain ⟨i1, i2⟩ := ones_law (ones u).1 _ o hw ho
  rw [← e] at i1 i2
  cases o with
  | none => exact Or.inl (i2 rfl)
  | some r' => exact Or.inr ⟨_, _, i1 r' rfl⟩

theorem out_B (u : List Sym) : Hlt sB u ∨ ∃ v, Ret sB u sA v := by
  rcases sym_cases (hd0 u) with h | h
  · exact Or.inr ⟨_, eB0 h⟩
  · rcases out_C u.tail with hh | ⟨b, v, hv⟩
    · exact Or.inl (hB1 h hh)
    · exact Or.inr ⟨_, eB1 h hv⟩

theorem out_D (u : List Sym) : Hlt sD u ∨ ∃ v, Ret sD u sA v := by
  rcases sym_cases (hd0 u) with h | h
  · rcases out_B u.tail with hh | ⟨v, hv⟩
    · exact Or.inl (hD0 h hh)
    · exact Or.inr ⟨_, eD0 h hv⟩
  · exact Or.inl (hD1 h)

/-- From every state a right move enters, on any tape, the run halts or comes back left of its
    start. -/
theorem exc (q : Fin 4) (p : Int) (t : Tape 2) (hq : HeavyReturn.EnteredR machine q) :
    ∃ k, PConf.halting machine (PConf.iter machine k (PConf.ofTape q p t)) ∨
      (PConf.iter machine k (PConf.ofTape q p t)).p < p := by
  obtain ⟨l, x, r⟩ := t
  have hA : ¬ HeavyReturn.EnteredR machine sA := by decide
  have ret : ∀ {X s : Fin 4} {v : List Sym}, Ret X (x :: r) s v →
      ∃ k, PConf.halting machine (PConf.iter machine k (PConf.ofTape X p ⟨l, x, r⟩)) ∨
        (PConf.iter machine k (PConf.ofTape X p ⟨l, x, r⟩)).p < p :=
    fun h => exc_of_RP (h l p)
  have hlt : ∀ {X : Fin 4}, Hlt X (x :: r) →
      ∃ k, PConf.halting machine (PConf.iter machine k (PConf.ofTape X p ⟨l, x, r⟩)) ∨
        (PConf.iter machine k (PConf.ofTape X p ⟨l, x, r⟩)).p < p :=
    fun h => exc_of_HP (h l p)
  match q, hq with
  | ⟨0, _⟩, hq => exact absurd hq hA
  | ⟨1, _⟩, _ =>
    rcases out_B (x :: r) with h | ⟨_, h⟩
    · exact hlt h
    · exact ret h
  | ⟨2, _⟩, _ =>
    rcases out_C (x :: r) with h | ⟨_, _, h⟩
    · exact hlt h
    · exact ret h
  | ⟨3, _⟩, _ =>
    rcases out_D (x :: r) with h | ⟨_, h⟩
    · exact hlt h
    · exact ret h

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

/-- Every configuration halts or enters the closed set. -/
theorem reaches : ∀ c, Rank.Reaches machine (Rank.settled machineClosed) c
  | .halted _ => ⟨0, rfl⟩
  | .running q t => HeavyReturn.reaches_left_walk (StepPotential.valid_of_cond cond) hwf walkers
      (p := 0) (P := ((t.right.length : Nat) : Int)) (returns q t)

/-- Run `machine` until it halts or enters the closed set. -/
def decider : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches machineClosed machine reaches

/-- `0LA1LB_1LA0RC_0RD1RC_0RB---` halts from a configuration exactly when `decider` says so. -/
theorem decided_table : MachineDecidedBy machine decider :=
  machineDecidedBy_of_reaches machineClosed_check _

/-- `machine` is the table of code 665,121,464, the hole's code in
    `decidability/data/4x2-holes.tsv`. -/
theorem code_eq : machine.code = 665121464 := by decide +kernel

/-- The same theorem for the machine of the hole's code. -/
theorem decided : MachineDecidedBy (TM.ofCode 4 2 665121464) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact decided_table

end Decidability.M4N2.Heavy.H44
