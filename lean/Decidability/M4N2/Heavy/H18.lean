import Utmost.HeavyReturn
import Decidability.M4N2.Heavy.Wall
import Utmost.Cell

/-!
# `---1LB_1RC0LB_0RB0LD_1LA1LD` (#18): decided by simulation, every excursion comes back

A hole of `(4, 2)` (`decidability/data/4x2-holes.tsv`, code 262,871,386), with its frontier on
the left and its step potential heavy on the right. This module works with the reflected table
`---1RB_1LC0RB_0LB0RD_1RA1RD` (`machine`), whose frontier is on the right as in
`Heavy/H44.lean`, and turns the result around with `machineDecidedBy_reflect` (`decided`).
`A`: 0 halts, 1 → 1RB. `B`: 0 → 1LC, 1 → 0RB. `C`: 0 → 0LB, 1 → 0RD. `D`: 0 → 1RA, 1 → 1RD.

**The reduction**, as for #44: `Utmost.HeavyReturn.reaches_left_walk` with the low-cell
certificate (`cond`), the walkers off the left end (`B` and `C` on a blank with nothing to their
left write `1 0 1 0 …` leftward for ever: the closed set `machineClosed`), and `hret`, which
`Wall.hret_of_exc` gets from `exc`: from every state a right move enters, on any tape, the run
halts or comes back left of its start.

**The excursions** (`decidability/targets/4x2-heavy-fib.md` §1-2). An excursion comes back in `C`
when it leaves a 1 on its first cell and in `B` when it leaves a 0, so it is a word `r` alone
(`Ev X u (some r)`), or a halt (`Ev X u none`). Then `B` is the successor of the word read in
lazy Fibonacci numeration (`inc`), and with `G` the second half of a visit to a cell holding 1
(`Gs`: `0 t ↦ 0 1 t`, and `u` starting with 1 goes to `D` on `u` with the cell's bit flipped in
front), `E_A(0v)` halts, `E_A(1v) = G(inc v)`, `E_D(0v) = G(E_A v)`, `E_D(1v) = G(E_D v)`.
That `E_D` ends is the whole difficulty: `E_D(1^k 0 1^{k2} x) = G^{k+2}(inc(1^{k2-1} x))`, and
for `k2` odd `G` calls `E_D` on what came back. The proof (`main`) is a strong induction on
length of two claims together: **A**, a returning `E_D` on a word starting with 1 is at most 2
cells longer and starts with `1011110` or `0 1^a`, `a ≥ 3` (with more shape when `a = 3` or the
word grew by 2), which collapses the chain `G^{k+2}`; and **B**, `E_D(K ++ S)` halts for
`K = 10111011110` and every `S`, by a measure on `S` read in blocks `Hh = 110111110`. The proof
is neon's (gaslamp consult, 2026-12-29), with B's induction on derivations replaced by that
measure.

The theorems use `propext` and `Quot.sound` at most.
-/

namespace Decidability.M4N2.Heavy.H18

open Utmost Wall

/-- Standard-format TM (4, 2): `---1RB_1LC0RB_0LB0RD_1RA1RD`, #18 reflected -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | _, _ => .halt

/-- The closed set: `B` or `C` on a blank with a blank left half (two left classes, blank and
    not; one right class). -/
def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 2 1 [0, 1, 1, 1] [0, 0] 20

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

theorem cond : LowCell.Cond machine := by decide

theorem hwf : machineClosed.wellFormed 2 = true := Mitm.wellFormed_of_check machineClosed_check

abbrev sA : Fin 4 := 0
abbrev sB : Fin 4 := 1
abbrev sC : Fin 4 := 2
abbrev sD : Fin 4 := 3

/-- `B` and `C` on a blank with nothing to their left are in the closed set, whatever lies to
    their right. -/
theorem closed_BC (q : Fin 4) (hq : q = sB ∨ q = sC) (r : List (Fin 2)) :
    Rank.settled machineClosed (.running q ⟨[], blank 2, r⟩ : Config 4 2) = true := by
  obtain ⟨_, hR, _, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have hr : machineClosed.classR r < 1 := machineClosed.classR_lt hR hdR r
  have key : ∀ c : Fin 1, machineClosed.nonhalt 0 1 0 c.val = true ∧
      machineClosed.nonhalt 0 2 0 c.val = true := by decide +kernel
  rcases hq with rfl | rfl
  · exact (key ⟨_, hr⟩).1
  · exact (key ⟨_, hr⟩).2

/-- Off the left end, every state a move to the left enters settles. -/
theorem walkers (q : Fin 4) (r : List (Fin 2)) (h : StepPotential.Entered machine q) :
    Rank.Reaches machine (Rank.settled machineClosed) (.running q ⟨[], blank 2, r⟩) := by
  have hA : ¬ StepPotential.Entered machine sA := by decide
  have hD : ¬ StepPotential.Entered machine sD := by decide
  match q, h with
  | ⟨0, _⟩, h => exact absurd h hA
  | ⟨1, _⟩, _ => exact ⟨0, closed_BC sB (Or.inl rfl) r⟩
  | ⟨2, _⟩, _ => exact ⟨0, closed_BC sC (Or.inr rfl) r⟩
  | ⟨3, _⟩, h => exact absurd h hD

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

theorem ret_L {X s : Fin 4} {x z : Sym} {u : List Sym} (hx : hd0 u = x)
    (h : machine.trans X x = .step z .L s) : Ret X u s (z :: u.tail) := by
  intro l p
  rw [hx]
  exact RP.stepL h

theorem ret_RL {X X' s s' : Fin 4} {x y z : Sym} {u v : List Sym} (hx : hd0 u = x)
    (h1 : machine.trans X x = .step y .R X') (hs : Ret X' u.tail s v)
    (h2 : machine.trans s y = .step z .L s') : Ret X u s' (z :: v) := by
  intro l p
  rw [hx]
  have hm := hs (y :: l) (p + 1)
  rw [show p + 1 - 1 = p by omega] at hm
  exact (RP.stepR h1).trans (hm.trans (RP.stepL h2))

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

/-! ### Words -/

/-- The other bit. -/
def nb : Sym → Sym
  | ⟨0, _⟩ => 1
  | _ => 0

/-- The other bit of the head in front of a word: what a cell holding 0 is left with when an
    excursion to its right comes back with `v`. -/
def flip (v : List Sym) : List Sym := nb (hd0 v) :: v

/-- The state an excursion comes back in: `C` when it leaves a 1 on its first cell, `B` a 0. -/
def ex (r : List Sym) : Fin 4 := match hd0 r with
  | ⟨0, _⟩ => sB
  | _ => sC

/-- `X` on `u` halts (`none`) or comes back with `r` (`some r`). -/
def Ev (X : Fin 4) (u : List Sym) : Option (List Sym) → Prop
  | none => Hlt X u
  | some r => Ret X u (ex r) r

/-- The successor in lazy Fibonacci numeration: what `B` does. -/
def inc : List Sym → List Sym
  | [] => [1]
  | ⟨0, _⟩ :: v => 1 :: v
  | _ :: v => flip (inc v)

theorem hd0_cons (x : Sym) (v : List Sym) : hd0 (x :: v) = x := rfl

theorem flip_of0 {v : List Sym} (h : hd0 v = 0) : flip v = 1 :: v := by
  unfold flip; rw [h]; rfl

theorem flip_of1 {v : List Sym} (h : hd0 v = 1) : flip v = 0 :: v := by
  unfold flip; rw [h]; rfl

theorem ex_of0 {v : List Sym} (h : hd0 v = 0) : ex v = sB := by
  unfold ex; rw [h]; rfl

theorem ex_of1 {v : List Sym} (h : hd0 v = 1) : ex v = sC := by
  unfold ex; rw [h]; rfl

/-- Right onto the rest writing 0, an excursion that comes back with `v`, then left: the cell is
    left with the other bit of `v`'s head. -/
theorem ret_flip {X X' : Fin 4} {x : Sym} {u v : List Sym} (hx : hd0 u = x)
    (h1 : machine.trans X x = .step 0 .R X') (hs : Ret X' u.tail (ex v) v) :
    Ret X u (ex (flip v)) (flip v) := by
  rcases sym_cases (hd0 v) with h | h
  · rw [ex_of0 h] at hs
    rw [flip_of0 h, ex_of1 rfl]
    exact ret_RL hx h1 hs rfl
  · rw [ex_of1 h] at hs
    rw [flip_of1 h, ex_of0 rfl]
    exact ret_RL hx h1 hs rfl

/-- **`B` is `inc`**, on every word. -/
theorem ev_B : ∀ u : List Sym, Ev sB u (some (inc u))
  | [] => by
    show Ret sB [] (ex [1]) [1]
    rw [ex_of1 rfl]
    exact ret_L (u := []) rfl rfl
  | x :: v => by
    rcases sym_cases x with rfl | rfl
    · show Ret sB _ (ex (1 :: v)) (1 :: v)
      rw [ex_of1 rfl]
      exact ret_L (u := 0 :: v) rfl rfl
    · show Ret sB _ (ex (flip (inc v))) (flip (inc v))
      exact ret_flip (u := 1 :: v) rfl rfl (ev_B v)

/-- The second half of a visit to a cell holding 1, after the excursion to its right came back
    with `o`. -/
inductive Gs : Option (List Sym) → Option (List Sym) → Prop
  | halt : Gs none none
  | zero {v : List Sym} : hd0 v = 0 → Gs (some v) (some (0 :: 1 :: v.tail))
  | one {v : List Sym} {o : Option (List Sym)} : hd0 v = 1 → Ev sD v o → Gs (some v) (o.map flip)

/-- Right onto the rest writing 1, an excursion `o₁`, then `G`. -/
theorem ev_G {X X' : Fin 4} {x : Sym} {u : List Sym} {o₁ o : Option (List Sym)}
    (hx : hd0 u = x) (h1 : machine.trans X x = .step 1 .R X') (hs : Ev X' u.tail o₁)
    (hg : Gs o₁ o) : Ev X u o := by
  cases hg with
  | halt => exact hlt_R hx h1 hs
  | @zero v hv =>
    show Ret X u (ex (0 :: 1 :: v.tail)) (0 :: 1 :: v.tail)
    have hs' : Ret X' u.tail sB v := by
      have h' : Ret X' u.tail (ex v) v := hs
      rw [ex_of0 hv] at h'; exact h'
    have hB : Ret sB v sC (1 :: v.tail) := ret_L hv rfl
    rw [ex_of0 rfl]
    exact ret_RRL hx h1 hs' rfl hB rfl
  | @one v o' hv hD =>
    have hs' : Ret X' u.tail sC v := by
      have h' : Ret X' u.tail (ex v) v := hs
      rw [ex_of1 hv] at h'; exact h'
    cases o' with
    | none => exact hlt_RR hx h1 hs' rfl hD
    | some v' =>
      show Ret X u (ex (flip v')) (flip v')
      have hD' : Ret sD v (ex v') v' := hD
      rcases sym_cases (hd0 v') with h | h
      · rw [ex_of0 h] at hD'
        rw [flip_of0 h, ex_of1 rfl]
        exact ret_RRL hx h1 hs' rfl hD' rfl
      · rw [ex_of1 h] at hD'
        rw [flip_of1 h, ex_of0 rfl]
        exact ret_RRL hx h1 hs' rfl hD' rfl

theorem ev_A0 {u : List Sym} (h : hd0 u = 0) : Ev sA u none := hlt_now h rfl

theorem ev_A1 {u : List Sym} {o : Option (List Sym)} (h : hd0 u = 1)
    (hg : Gs (some (inc u.tail)) o) : Ev sA u o :=
  ev_G h rfl (ev_B u.tail) hg

theorem ev_D0 {u : List Sym} {o₁ o : Option (List Sym)} (h : hd0 u = 0) (hs : Ev sA u.tail o₁)
    (hg : Gs o₁ o) : Ev sD u o :=
  ev_G h rfl hs hg

theorem ev_D1 {u : List Sym} {o₁ o : Option (List Sym)} (h : hd0 u = 1) (hs : Ev sD u.tail o₁)
    (hg : Gs o₁ o) : Ev sD u o :=
  ev_G h rfl hs hg

/-! ### Chains of `G` -/

/-- `G` applied `k` times, the first innermost. -/
inductive Gn : Nat → Option (List Sym) → Option (List Sym) → Prop
  | zero (o : Option (List Sym)) : Gn 0 o o
  | succ {k : Nat} {o o₁ o₂ : Option (List Sym)} : Gn k o o₁ → Gs o₁ o₂ → Gn (k + 1) o o₂

theorem gn_add {o o₁ : Option (List Sym)} {a : Nat} (h : Gn a o o₁) :
    ∀ {b : Nat} {o₂ : Option (List Sym)}, Gn b o₁ o₂ → Gn (a + b) o o₂
  | 0, _, h' => by cases h'; exact h
  | _ + 1, _, Gn.succ h1 h2 => Gn.succ (gn_add h h1) h2

theorem gn_split {o o₂ : Option (List Sym)} (a : Nat) :
    ∀ (b : Nat), Gn (a + b) o o₂ → ∃ o₁, Gn a o o₁ ∧ Gn b o₁ o₂
  | 0, h => ⟨o₂, h, Gn.zero _⟩
  | b + 1, h => by
    cases h with
    | succ h1 h2 =>
      obtain ⟨o₁, ha, hb⟩ := gn_split a b h1
      exact ⟨o₁, ha, Gn.succ hb h2⟩

theorem gn_first {o o₁ o₂ : Option (List Sym)} {k : Nat} (h : Gs o o₁) (h' : Gn k o₁ o₂) :
    Gn (k + 1) o o₂ := by
  have := gn_add (Gn.succ (Gn.zero o) h) h'
  rw [Nat.add_comm] at this
  exact this

theorem gn_none : ∀ k : Nat, Gn k none none
  | 0 => Gn.zero _
  | k + 1 => Gn.succ (gn_none k) Gs.halt

/-- A run of 1s in front. -/
def ones (k : Nat) : List Sym := List.replicate k 1

theorem ones_length (k : Nat) : (ones k).length = k := List.length_replicate

theorem ones_snoc : ∀ (k : Nat) (t : List Sym), ones k ++ 1 :: t = ones (k + 1) ++ t
  | 0, _ => rfl
  | k + 1, t => by
    show 1 :: (ones k ++ 1 :: t) = 1 :: (ones (k + 1) ++ t)
    rw [ones_snoc k t]

theorem ones_add : ∀ (a b : Nat) (t : List Sym), ones (a + b) ++ t = ones a ++ (ones b ++ t)
  | 0, b, t => by rw [Nat.zero_add]; rfl
  | a + 1, b, t => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    show 1 :: (ones (a + b) ++ t) = 1 :: (ones a ++ (ones b ++ t))
    rw [ones_add a b t]

/-- `(10)^j`. -/
def alt : Nat → List Sym
  | 0 => []
  | j + 1 => 1 :: 0 :: alt j

theorem alt_length : ∀ j : Nat, (alt j).length = 2 * j
  | 0 => rfl
  | j + 1 => by
    show (alt j).length + 1 + 1 = 2 * (j + 1)
    rw [alt_length j]; omega

theorem hd0_alt1 : ∀ (j : Nat) (t : List Sym), hd0 (alt j ++ 1 :: t) = 1
  | 0, _ => rfl
  | _ + 1, _ => rfl

/-- `G` on a word starting with a 0, `m` times. -/
theorem gn_zero : ∀ (m : Nat) (t : List Sym), Gn m (some (0 :: t)) (some (0 :: ones m ++ t))
  | 0, _ => Gn.zero _
  | m + 1, t => Gn.succ (gn_zero m t) (Gs.zero rfl)

/-- `E_D` on `1^k x`: `G` `k` times on `E_D x`. -/
theorem ed_ones : ∀ (k : Nat) (x : List Sym) {o₀ o : Option (List Sym)}, Ev sD x o₀ →
    Gn k o₀ o → Ev sD (ones k ++ x) o
  | 0, _, _, _, h, hg => by cases hg; exact h
  | k + 1, x, _, _, h, Gn.succ h1 h2 => ev_D1 rfl (ed_ones k x h h1) h2

/-- `E_D` on `1^k 0 1 v`: `G` `k + 2` times on `inc v`. -/
theorem ed_core {k : Nat} {x : List Sym} {o : Option (List Sym)} (h0 : hd0 x = 0)
    (h1 : hd0 x.tail = 1) (hg : Gn (k + 2) (some (inc x.tail.tail)) o) :
    Ev sD (ones k ++ x) o := by
  rw [Nat.add_comm] at hg
  obtain ⟨o₂, h2, hk⟩ := gn_split 2 k hg
  cases h2 with
  | succ h3 hb =>
    cases h3 with
    | succ h4 ha =>
      cases h4
      exact ed_ones k x (ev_D0 h0 (ev_A1 h1 ha) hb) hk

/-- `E_D` on `1^k 0 0 …` or `1^k` halts. -/
theorem ed_halt {k : Nat} {x : List Sym} (h0 : hd0 x = 0) (h1 : hd0 x.tail = 0) :
    Ev sD (ones k ++ x) none :=
  ed_ones k x (ev_D0 h0 (ev_A0 h1) Gs.halt) (gn_none k)

/-! ### `inc` on runs of 1s -/

theorem inc_runs : ∀ (j : Nat) (x : List Sym), hd0 x = 0 →
    inc (ones (2 * j) ++ x) = alt j ++ (1 :: x.tail) ∧
    inc (ones (2 * j + 1) ++ x) = 0 :: (alt j ++ (1 :: x.tail))
  | 0, x, h => by
    have e : inc x = 1 :: x.tail := by
      cases x with
      | nil => rfl
      | cons y x' => rw [show y = 0 from h]; rfl
    refine ⟨e, ?_⟩
    show flip (inc x) = _
    rw [e, flip_of1 rfl]; rfl
  | j + 1, x, h => by
    obtain ⟨_, ih⟩ := inc_runs j x h
    have e1 : inc (ones (2 * (j + 1)) ++ x) = alt (j + 1) ++ (1 :: x.tail) := by
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega]
      show flip (inc (ones (2 * j + 1) ++ x)) = _
      rw [ih, flip_of0 rfl]; rfl
    refine ⟨e1, ?_⟩
    show flip (inc (ones (2 * (j + 1)) ++ x)) = _
    rw [e1, flip_of1 (hd0_alt1 (j + 1) _)]

/-! ### Closed forms -/

/-- **Case 1**, an even second run: `E_D(1^k 0 1^{2j+2} x) = 0 1^{k+2} (10)^j 1 x'`. -/
theorem ed_case1 (k j : Nat) {x2 : List Sym} (h2 : hd0 x2 = 0) :
    Ev sD (ones k ++ (0 :: (ones (2 * j + 2) ++ x2)))
      (some (0 :: (ones (k + 2) ++ (alt j ++ (1 :: x2.tail))))) := by
  have hi : inc (ones (2 * j + 1) ++ x2) = 0 :: (alt j ++ (1 :: x2.tail)) := (inc_runs j x2 h2).2
  have hg := gn_zero (k + 2) (alt j ++ (1 :: x2.tail))
  rw [← hi] at hg
  exact ed_core (x := 0 :: (ones (2 * j + 2) ++ x2)) rfl rfl hg

/-- **Lemma 0**: `E_D(1^k 0 (10)^j 1)` halts. -/
theorem ed_L0 : ∀ (j k : Nat), Ev sD (ones k ++ (0 :: (alt j ++ [1]))) none
  | 0, k => by
    have h1 : Ev sD (inc (0 :: (alt 0 ++ [1]) : List Sym).tail.tail) none :=
      ed_halt (k := 1) (x := []) rfl rfl
    exact ed_core (x := 0 :: (alt 0 ++ [1])) rfl rfl (gn_first (Gs.one rfl h1) (gn_none (k + 1)))
  | 1, k => by
    have h1 : Ev sD (inc (0 :: (alt 1 ++ [1]) : List Sym).tail.tail) none :=
      ed_halt (k := 2) (x := []) rfl rfl
    exact ed_core (x := 0 :: (alt 1 ++ [1])) rfl rfl (gn_first (Gs.one rfl h1) (gn_none (k + 1)))
  | j + 2, k => by
    have h1 : Ev sD (inc (0 :: (alt (j + 2) ++ [1]) : List Sym).tail.tail) none := ed_L0 j 2
    exact ed_core (x := 0 :: (alt (j + 2) ++ [1])) rfl rfl
      (gn_first (Gs.one rfl h1) (gn_none (k + 1)))

theorem ed_alt1 : ∀ j : Nat, Ev sD (alt j ++ [1]) none
  | 0 => ed_halt (k := 1) (x := []) rfl rfl
  | j + 1 => ed_L0 j 1

theorem ed_ones3alt : ∀ q : Nat, Ev sD (ones 3 ++ (alt q ++ [1])) none
  | 0 => ed_halt (k := 4) (x := []) rfl rfl
  | q + 1 => ed_L0 q 4

/-- `1011110`. -/
def P1 : List Sym := [1, 0, 1, 1, 1, 1, 0]

/-- **The fixed-prefix loop**: `G^{i+1}(1 0 1^{2q+4} x1) = 1011110 1^i (10)^q 1 x1'`, with no
    further call. -/
theorem loop (q : Nat) {x1 : List Sym} (hx : hd0 x1 = 0) : ∀ i : Nat,
    Gn (i + 1) (some (1 :: 0 :: (ones (2 * q + 4) ++ x1)))
      (some (P1 ++ (ones i ++ (alt q ++ (1 :: x1.tail)))))
  | 0 => by
    have h := ed_case1 1 (q + 1) hx
    rw [show 2 * (q + 1) + 2 = 2 * q + 4 by omega] at h
    have g := Gs.one (v := ones 1 ++ (0 :: (ones (2 * q + 4) ++ x1))) rfl h
    rw [Option.map_some, flip_of0 rfl] at g
    exact Gn.succ (Gn.zero _) g
  | i + 1 => by
    have ih := loop q hx i
    have h := ed_case1 1 1 (x2 := 0 :: (ones i ++ (alt q ++ (1 :: x1.tail)))) rfl
    have g := Gs.one (v := ones 1 ++ (0 :: (ones (2 * 1 + 2) ++
      (0 :: (ones i ++ (alt q ++ (1 :: x1.tail))))))) rfl h
    rw [Option.map_some, flip_of0 rfl] at g
    exact Gn.succ ih g

/-! ## Every excursion in `D` ends -/

/-! ### Words, read in runs -/

/-- The number of leading 1s of a word, and what follows them. -/
def lead : List Sym → Nat × List Sym
  | [] => (0, [])
  | x :: xs => match x with
    | ⟨1, _⟩ => ((lead xs).1 + 1, (lead xs).2)
    | ⟨0, h⟩ => (0, ⟨0, h⟩ :: xs)

theorem lead_spec : ∀ u : List Sym, u = ones (lead u).1 ++ (lead u).2 ∧ hd0 (lead u).2 = 0
  | [] => ⟨rfl, rfl⟩
  | ⟨0, _⟩ :: xs => ⟨rfl, rfl⟩
  | ⟨1, _⟩ :: xs => by
    obtain ⟨e, h⟩ := lead_spec xs
    refine ⟨?_, h⟩
    show _ = (1 : Sym) :: (ones (lead xs).1 ++ (lead xs).2)
    rw [← e]
    rfl

theorem lead_cons1 (u : List Sym) : (lead (1 :: u)).1 = (lead u).1 + 1 := rfl

theorem lead_unique : ∀ (a b : Nat) {x y : List Sym}, ones a ++ x = ones b ++ y → hd0 x = 0 →
    hd0 y = 0 → a = b ∧ x = y
  | 0, 0, _, _, e, _, _ => ⟨rfl, e⟩
  | 0, b + 1, x, y, e, hx, _ => by
    have e1 : hd0 x = 1 := by rw [show x = ones (b + 1) ++ y from e]; rfl
    rw [e1] at hx
    exact absurd hx (by decide)
  | a + 1, 0, x, y, e, _, hy => by
    have e1 : hd0 y = 1 := by rw [show y = ones (a + 1) ++ x from e.symm]; rfl
    rw [e1] at hy
    exact absurd hy (by decide)
  | a + 1, b + 1, _, _, e, hx, hy => by
    have e' := List.cons.inj e
    obtain ⟨h1, h2⟩ := lead_unique a b e'.2 hx hy
    exact ⟨by rw [h1], h2⟩

theorem lead_of {a : Nat} {x : List Sym} (hx : hd0 x = 0) : (lead (ones a ++ x)).1 = a := by
  obtain ⟨e, h⟩ := lead_spec (ones a ++ x)
  exact (lead_unique _ _ e.symm h hx).1

theorem hd0_ne {x : List Sym} (h0 : hd0 x = 0) (h1 : hd0 x = 1) : False := by
  rw [h0] at h1; exact absurd h1 (by decide)

theorem len_ne {x : List Sym} (h : x ≠ []) : x.length = x.tail.length + 1 := by
  cases x with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

theorem ne_of_tail {x : List Sym} (h : x.tail ≠ []) : x ≠ [] := by
  intro e; rw [e] at h; exact h rfl

theorem cons_of_hd0 {x : List Sym} (hx : hd0 x = 0) (h : x ≠ []) : x = 0 :: x.tail := by
  cases x with
  | nil => exact absurd rfl h
  | cons y _ => rw [show y = 0 from hx]; rfl

/-- `011110`, `0111011110`, `K = 10111011110` and `Hh = 110111110`. -/
def Q6 : List Sym := [0, 1, 1, 1, 1, 0]
def P4 : List Sym := [0, 1, 1, 1, 0, 1, 1, 1, 1, 0]
def K : List Sym := [1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 0]
def Hh : List Sym := [1, 1, 0, 1, 1, 1, 1, 1, 0]

/-- **What a returning `E_D` on a word starting with 1 looks like.** -/
def Good (w r : List Sym) : Prop :=
  r.length ≤ w.length + 2 ∧
  ((∃ S, r = P1 ++ S) ∨
   (∃ a x1, r = 0 :: (ones a ++ x1) ∧ hd0 x1 = 0 ∧ 3 ≤ a ∧ (a = 3 → ∃ W, x1 = Q6 ++ W) ∧
      (x1 = [] → r.length ≤ w.length ∨
        (r.length = w.length + 1 ∧ w = ones (lead w).1 ++ [0, 1, 1])))) ∧
  (hd0 r = 0 → r.length = w.length + 2 → ∃ W, r = 0 :: (ones ((lead w).1 + 2) ++ (Q6 ++ W))) ∧
  ((lead w).1 = 1 → hd0 w.tail.tail = 1 → hd0 w.tail.tail.tail = 0 → hd0 r = 0 →
      ∃ W, r = P4 ++ W)

/-- Claim A below `N`. -/
def AP (N : Nat) : Prop :=
  ∀ w : List Sym, hd0 w = 1 → w.length < N → ∃ o, Ev sD w o ∧ ∀ r, o = some r → Good w r

/-- Claim B below `N`. -/
def BP (N : Nat) : Prop :=
  ∀ S : List Sym, S.length + 6 < N → Ev sD (K ++ S) none

/-! ### The chain `G^m` once `E_D` has come back on `z0` -/

/-- What `G^m` on `z0` gives when it comes back, from what `E_D` on `z0` gave. -/
def ChainOut (m : Nat) (z0 : List Sym) (o1 : Option (List Sym)) (r : List Sym) : Prop :=
  (∃ S, o1 = some (P1 ++ S) ∧ r = 0 :: (ones m ++ (Q6 ++ S))) ∨
  (∃ q x1, o1 = some (0 :: (ones (2 * q + 4) ++ x1)) ∧ hd0 x1 = 0 ∧
     (x1 = [] → (0 :: (ones (2 * q + 4) ++ x1)).length ≤ z0.length ∨
        ((0 :: (ones (2 * q + 4) ++ x1)).length = z0.length + 1 ∧
          z0 = ones (lead z0).1 ++ [0, 1, 1])) ∧
     r = P1 ++ (ones (m - 2) ++ (alt q ++ (1 :: x1.tail))))

theorem chain {N : Nat} (hA : AP N) (hB : BP N) {m : Nat} (hm : 3 ≤ m) {z0 : List Sym}
    (hz : hd0 z0 = 1) (hl : z0.length + 3 ≤ N) {o1 : Option (List Sym)} (h1 : Ev sD z0 o1)
    (hg : ∀ r, o1 = some r → Good z0 r) :
    ∃ o, Gn m (some z0) o ∧ ∀ r, o = some r → ChainOut m z0 o1 r := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have g0 := Gs.one hz h1
  cases o1 with
  | none =>
    exact ⟨none, gn_first g0 (gn_none m'), fun _ e => by cases e⟩
  | some y1 =>
    obtain ⟨hlen, hshape, _, _⟩ := hg y1 rfl
    rw [Option.map_some] at g0
    rcases hshape with ⟨S, rfl⟩ | ⟨a, x1, rfl, hx1, ha, ha3, hx1n⟩
    · -- `y1 = 1011110 S`
      rw [flip_of1 rfl] at g0
      refine ⟨_, gn_first g0 (gn_zero m' (P1 ++ S)), fun r e => Or.inl ⟨S, rfl, ?_⟩⟩
      cases e
      show 0 :: (ones m' ++ (1 :: (Q6 ++ S))) = _
      rw [ones_snoc]
    · rw [flip_of0 rfl] at g0
      rcases Nat.mod_two_eq_zero_or_one a with hp | hp
      · -- `a` even: the loop
        obtain ⟨q, rfl⟩ : ∃ q, a = 2 * q + 4 := ⟨(a - 4) / 2, by omega⟩
        have hl' := loop q hx1 (m' - 1)
        rw [show m' - 1 + 1 = m' by omega] at hl'
        refine ⟨_, gn_first g0 hl', fun r e => Or.inr ⟨q, x1, rfl, hx1, ?_, ?_⟩⟩
        · exact hx1n
        · cases e; rw [show m' + 1 - 2 = m' - 1 by omega]
      · by_cases h3 : a = 3
        · -- `a = 3`: `K ++ W` halts
          obtain ⟨W, rfl⟩ := ha3 h3
          subst h3
          have hW : W.length + 6 < N := by
            simp only [List.length_cons, List.length_append, ones_length, Q6,
              List.length_nil] at hlen
            omega
          have g1 := Gs.one (v := K ++ W) rfl (hB W hW)
          refine ⟨none, gn_first g0 ?_, fun _ e => by cases e⟩
          rw [show m' = (m' - 1) + 1 by omega]
          exact gn_first g1 (gn_none _)
        · -- `a ≥ 5` odd: `E_D(1 0 1^a x1) = G^3(z1)`
          obtain ⟨q, rfl⟩ : ∃ q, a = 2 * q + 1 := ⟨a / 2, by omega⟩
          have hq : 2 ≤ q := by omega
          have hi : inc (ones (2 * q) ++ x1) = alt q ++ (1 :: x1.tail) := (inc_runs q x1 hx1).1
          -- what `E_D` on `1 0 1^a x1` does, given `G^3` on `z1`
          have hcore : ∀ o', Gn 3 (some (alt q ++ (1 :: x1.tail))) o' →
              Ev sD (ones 1 ++ (0 :: (ones (2 * q + 1) ++ x1))) o' := by
            intro o' h'
            rw [← hi] at h'
            exact ed_core (x := 0 :: (ones (2 * q + 1) ++ x1)) rfl rfl h'
          have hz1 : hd0 (alt q ++ (1 :: x1.tail)) = 1 := hd0_alt1 q _
          -- the result `none` of `E_D` on `1 0 1^a x1`, then of the whole chain
          have fin : Ev sD (ones 1 ++ (0 :: (ones (2 * q + 1) ++ x1))) none →
              ∃ o, Gn (m' + 1) (some z0) o ∧ ∀ r, o = some r →
                ChainOut (m' + 1) z0 (some (0 :: (ones (2 * q + 1) ++ x1))) r := by
            intro hE
            have g1 := Gs.one (v := ones 1 ++ (0 :: (ones (2 * q + 1) ++ x1))) rfl hE
            refine ⟨none, gn_first g0 ?_, fun _ e => by cases e⟩
            rw [show m' = (m' - 1) + 1 by omega]
            exact gn_first g1 (gn_none _)
          cases ht : x1.tail with
          | nil =>
            rw [ht] at hcore hz1
            have hE := ed_alt1 q
            exact fin (hcore none (gn_first (Gs.one hz1 hE) (gn_none 2)))
          | cons t ts =>
            have hx1ne : x1 ≠ [] := ne_of_tail (by rw [ht]; exact List.cons_ne_nil _ _)
            have lx1 := len_ne hx1ne
            have hz1l : (alt q ++ (1 :: x1.tail)).length < N := by
              simp only [List.length_cons, List.length_append, ones_length, alt_length] at hlen ⊢
              omega
            obtain ⟨u1, hu1, hgu⟩ := hA _ hz1 hz1l
            cases u1 with
            | none => exact fin (hcore none (gn_first (Gs.one hz1 hu1) (gn_none 2)))
            | some r1 =>
              obtain ⟨hl1, hs1, _, h4⟩ := hgu r1 rfl
              -- `z1` starts with `1010`
              have hlead : (lead (alt q ++ (1 :: x1.tail))).1 = 1 := by
                obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
                exact lead_of (a := 1) (x := 0 :: (alt q' ++ (1 :: x1.tail))) rfl
              have hd2 : hd0 (alt q ++ (1 :: x1.tail)).tail.tail = 1 := by
                obtain ⟨q', rfl⟩ : ∃ q', q = q' + 2 := ⟨q - 2, by omega⟩
                rfl
              have hd3 : hd0 (alt q ++ (1 :: x1.tail)).tail.tail.tail = 0 := by
                obtain ⟨q', rfl⟩ : ∃ q', q = q' + 2 := ⟨q - 2, by omega⟩
                rfl
              rcases sym_cases (hd0 r1) with hr | hr
              · -- `r1 = 0111011110 S2`: `K ++ S2` halts
                obtain ⟨S2, rfl⟩ := h4 hlead hd2 hd3 hr
                have hS2 : S2.length + 6 < N := by
                  simp only [List.length_cons, List.length_append, ones_length, alt_length, P4,
                    List.length_nil] at hl1 hlen
                  omega
                have ga := Gs.one hz1 hu1
                rw [Option.map_some, flip_of0 rfl] at ga
                have gb := Gs.one (v := K ++ S2) rfl (hB S2 hS2)
                exact fin (hcore none (gn_first ga (gn_first gb (gn_none 1))))
              · -- `r1 = 1011110 S2`
                obtain ⟨S2, rfl⟩ : ∃ S2, r1 = P1 ++ S2 := by
                  rcases hs1 with h | ⟨_, _, e, _⟩
                  · exact h
                  · rw [e] at hr; exact (hd0_ne rfl hr).elim
                have hS2 : S2.length + 6 < N := by
                  simp only [List.length_cons, List.length_append, ones_length, alt_length, P1,
                    List.length_nil] at hl1 hlen
                  omega
                have ga := Gs.one hz1 hu1
                rw [Option.map_some, flip_of1 rfl] at ga
                have hE := hcore _ (gn_first ga (gn_zero 2 (P1 ++ S2)))
                have g1 := Gs.one (v := ones 1 ++ (0 :: (ones (2 * q + 1) ++ x1))) rfl hE
                rw [Option.map_some] at g1
                have g1' : Gs (some (1 :: 0 :: (ones (2 * q + 1) ++ x1))) (some (K ++ S2)) := g1
                have g2 := Gs.one (v := K ++ S2) rfl (hB S2 hS2)
                refine ⟨none, gn_first g0 ?_, fun _ e => by cases e⟩
                rw [show m' = (m' - 2) + 1 + 1 by omega]
                exact gn_first g1' (gn_first g2 (gn_none _))

/-! ### Claim A one cell further -/

theorem good_case1 {k j : Nat} {x2 : List Sym} (hk : 1 ≤ k) (hx2 : hd0 x2 = 0) :
    Good (ones k ++ (0 :: (ones (2 * j + 2) ++ x2)))
      (0 :: (ones (k + 2) ++ (alt j ++ (1 :: x2.tail)))) := by
  have hlead : (lead (ones k ++ (0 :: (ones (2 * j + 2) ++ x2)))).1 = k := lead_of rfl
  have lt := List.length_tail (l := x2)
  have hl : (0 :: (ones (k + 2) ++ (alt j ++ (1 :: x2.tail)))).length ≤
      (ones k ++ (0 :: (ones (2 * j + 2) ++ x2))).length + 1 := by
    simp only [List.length_cons, List.length_append, ones_length, alt_length]
    omega
  refine ⟨by omega, Or.inr ?_, fun _ e => (by omega : False).elim, ?_⟩
  · cases j with
    | zero =>
      obtain ⟨e3, h3⟩ := lead_spec x2.tail
      refine ⟨k + 3 + (lead x2.tail).1, (lead x2.tail).2, ?_, h3, by omega,
        fun h => (by omega : False).elim, fun _ => ?_⟩
      · show 0 :: (ones (k + 2) ++ (1 :: x2.tail)) =
          0 :: (ones (k + 3 + (lead x2.tail).1) ++ (lead x2.tail).2)
        rw [ones_add (k + 3), ← e3, ones_snoc]
      · cases x2 with
        | nil =>
          refine Or.inr ⟨?_, by rw [hlead]; rfl⟩
          simp only [List.length_cons, List.length_append, ones_length, alt_length, List.tail_nil,
            List.length_nil] <;> omega
        | cons y ys =>
          refine Or.inl ?_
          simp only [List.length_cons, List.length_append, ones_length, alt_length, List.tail_cons]
          omega
    | succ j' =>
      refine ⟨k + 3, 0 :: (alt j' ++ (1 :: x2.tail)), ?_, rfl, by omega,
        fun h => (by omega : False).elim, fun h => by cases h⟩
      show 0 :: (ones (k + 2) ++ (1 :: 0 :: (alt j' ++ (1 :: x2.tail)))) = _
      rw [ones_snoc]
  · intro h1 _ h3 _
    rw [hlead] at h1
    subst h1
    exact (hd0_ne h3 rfl).elim

theorem good_chain {k j : Nat} {x2 : List Sym} {o1 : Option (List Sym)} {r : List Sym}
    (hk : 1 ≤ k) (hx2 : x2 ≠ [])
    (hg : ∀ r', o1 = some r' → Good (alt j ++ (1 :: x2.tail)) r')
    (hc : ChainOut (k + 2) (alt j ++ (1 :: x2.tail)) o1 r) :
    Good (ones k ++ (0 :: (ones (2 * j + 1) ++ x2))) r := by
  have hlead : (lead (ones k ++ (0 :: (ones (2 * j + 1) ++ x2)))).1 = k := lead_of rfl
  have lx2 := len_ne hx2
  rcases hc with ⟨S, rfl, rfl⟩ | ⟨q, x1, rfl, hx1, hx1n, rfl⟩
  · have h1 := (hg _ rfl).1
    refine ⟨?_, Or.inr ⟨k + 2, Q6 ++ S, rfl, rfl, by omega, fun _ => ⟨S, rfl⟩,
      fun h => by cases h⟩, fun _ _ => ⟨S, by rw [hlead]⟩, ?_⟩
    · simp only [List.length_cons, List.length_append, ones_length, alt_length, P1, Q6,
        List.length_nil] at h1 ⊢
      omega
    · intro hk1 _ _ _
      rw [hlead] at hk1
      subst hk1
      exact ⟨S, rfl⟩
  · have h1 := (hg _ rfl).1
    refine ⟨?_, Or.inl ⟨_, rfl⟩, fun h => (hd0_ne h rfl).elim, fun _ _ _ h => (hd0_ne h rfl).elim⟩
    cases x1 with
    | nil =>
      rcases hx1n rfl with h | ⟨h, _⟩ <;>
      simp only [List.length_cons, List.length_append, ones_length, alt_length, P1,
        List.length_nil, List.tail_nil] at h h1 ⊢ <;>
      omega
    | cons y ys =>
      simp only [List.length_cons, List.length_append, ones_length, alt_length, P1,
        List.length_nil, List.tail_cons] at h1 ⊢
      omega

theorem stepA {N : Nat} (hA : AP N) (hB : BP N) : AP (N + 1) := by
  intro w hw hlen
  rcases Nat.lt_or_ge w.length N with hlt | hge
  · exact hA w hw hlt
  obtain ⟨k, x, rfl, hx⟩ : ∃ k x, w = ones k ++ x ∧ hd0 x = 0 :=
    ⟨_, _, (lead_spec w).1, (lead_spec w).2⟩
  have hk : 1 ≤ k := by
    cases k with
    | zero => exact (hd0_ne hx hw).elim
    | succ _ => omega
  rcases sym_cases (hd0 x.tail) with h1 | h1
  · exact ⟨none, ed_halt hx h1, fun _ e => by cases e⟩
  have hxt : x.tail ≠ [] := fun e => by rw [e] at h1; exact hd0_ne rfl h1
  obtain ⟨k2, x2, e2, hx2⟩ : ∃ k2 x2, x.tail = ones k2 ++ x2 ∧ hd0 x2 = 0 :=
    ⟨_, _, (lead_spec x.tail).1, (lead_spec x.tail).2⟩
  have ex : x = 0 :: (ones k2 ++ x2) := by rw [cons_of_hd0 hx (ne_of_tail hxt), e2]
  subst ex
  have hk2 : 1 ≤ k2 := by
    cases k2 with
    | zero => exact (hd0_ne hx2 h1).elim
    | succ _ => omega
  rcases Nat.mod_two_eq_zero_or_one k2 with hp | hp
  · -- an even second run
    obtain ⟨j, rfl⟩ : ∃ j, k2 = 2 * j + 2 := ⟨(k2 - 2) / 2, by omega⟩
    exact ⟨_, ed_case1 k j hx2, fun r e => by cases e; exact good_case1 hk hx2⟩
  · -- an odd second run
    obtain ⟨j, rfl⟩ : ∃ j, k2 = 2 * j + 1 := ⟨k2 / 2, by omega⟩
    have hi : inc (ones (2 * j) ++ x2) = alt j ++ (1 :: x2.tail) := (inc_runs j x2 hx2).1
    have hcore : ∀ o', Gn (k + 2) (some (alt j ++ (1 :: x2.tail))) o' →
        Ev sD (ones k ++ (0 :: (ones (2 * j + 1) ++ x2))) o' := by
      intro o' h'
      rw [← hi] at h'
      exact ed_core (x := 0 :: (ones (2 * j + 1) ++ x2)) rfl rfl h'
    have hz : hd0 (alt j ++ (1 :: x2.tail)) = 1 := hd0_alt1 j _
    cases ht : x2.tail with
    | nil =>
      rw [ht] at hcore hz
      exact ⟨none, hcore none (gn_first (Gs.one hz (ed_alt1 j)) (gn_none (k + 1))),
        fun _ e => by cases e⟩
    | cons t ts =>
      have hx2ne : x2 ≠ [] := ne_of_tail (by rw [ht]; exact List.cons_ne_nil _ _)
      have lx2 := len_ne hx2ne
      have hzl : (alt j ++ (1 :: x2.tail)).length + 3 ≤ N := by
        simp only [List.length_cons, List.length_append, ones_length, alt_length] at hge hlen ⊢
        omega
      obtain ⟨o1, h1', hg1⟩ := hA _ hz (by omega)
      obtain ⟨o, hgn, hc⟩ := chain hA hB (m := k + 2) (by omega) hz hzl h1' hg1
      exact ⟨o, hcore o hgn, fun r e => good_chain hk hx2ne hg1 (hc r e)⟩

end Decidability.M4N2.Heavy.H18
