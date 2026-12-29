/-!
# T3's interior bounce on runs and gaps

The interior of T3 (`---0LB_1RC0LC_1RD1LD_1LA0RB`, `decidability/targets/4x2-block-bouncers.md`
sections 15 to 17) at a left turn: `L`, the left runs of 1s nearest first, the head run counting
the `1 1` behind `D`; `R`, the gaps of the right word, `w` (two adjacent 1s, a wall), `o` (one
0) and `t` (two 0s). A bounce is the right pass `rp`, which reads gaps up to the first wall
into runs, and the left pass `lp`, a carry over the runs that writes gaps back.
-/

namespace Decidability.M4N2.Blocks.T3Model

/-- A gap between two 1s of the right word. -/
inductive Gp
  | w
  | o
  | t
  deriving DecidableEq, Repr

open Gp

/-- The run nearest the head gains two 1s (a blank side gives a run of two). -/
def bump : List Nat → List Nat
  | [] => [2]
  | r :: L => (r + 2) :: L

/-- The right pass: a gap 1 lengthens the head run by two, a gap 2 starts a run of two, and a
wall (or the end) stops it. -/
def rp : List Nat → List Gp → List Nat × List Gp
  | L, [] => (L, [])
  | L, w :: R => (L, w :: R)
  | L, o :: R => rp (bump L) R
  | L, t :: R => rp (2 :: L) R

/-- The left pass with carry `c`: a run `r` gives `v = r - c`; `v % 3 = 0` is the left turn,
`1` writes `o t^(v/3)` and goes on with carry 0, `2` writes `w t^(v/3+1)` and goes on with carry
1. Past the last run, carry 0 turns at the blank and carry 1 halts (`none`). -/
def lp : Nat → List Nat → List Gp → Option (List Nat × List Gp)
  | 0, [], acc => some ([2], acc)
  | _ + 1, [], _ => none
  | c, r :: L, acc =>
    if (r - c) % 3 = 0 then some (bump L, List.replicate ((r - c) / 3) t ++ acc)
    else if (r - c) % 3 = 1 then lp 0 L (o :: (List.replicate ((r - c) / 3) t ++ acc))
    else lp 1 L (w :: (List.replicate ((r - c) / 3 + 1) t ++ acc))

/-- What the left pass writes onto: the gaps past the wall, or `[o]` at the right frontier. -/
def acc0 : List Gp → List Gp
  | w :: S => S
  | _ => [o]

/-- One bounce, from a left turn to the next (`none`: the machine halts). -/
def next (L : List Nat) (R : List Gp) : Option (List Nat × List Gp) :=
  lp 0 (rp L R).1 (acc0 (rp L R).2)

/-- The clean bouncer at a left turn: `rho = []`, gaps `(1 2)^k 1`. -/
def cleanR : Nat → List Gp
  | 0 => [o]
  | k + 1 => o :: t :: cleanR k

theorem rp_idem : ∀ (L : List Nat) (R : List Gp), rp (rp L R).1 (rp L R).2 = rp L R
  | _, [] => rfl
  | _, w :: _ => rfl
  | L, o :: R => rp_idem (bump L) R
  | L, t :: R => rp_idem (2 :: L) R

/-! ## Settling, for any predicate closed under bounces

`P` is any predicate on left turns that is closed backward under `next`, holds where the machine
halts, and holds on the clean bouncer. `E L R` is `P` read through the right pass: it holds at
`(L, R)` when `P` holds at every left turn whose right pass ends where that of `(L, R)` does. -/

section Settle

variable {P : List Nat → List Gp → Prop}
  (hn : ∀ L R L' R', next L R = some (L', R') → P L' R' → P L R)
  (hh : ∀ L R, next L R = none → P L R)
  (hc : ∀ k, P [2] (cleanR k))

/-- `P` at every left turn whose right pass ends at `rp L R`. -/
def E (P : List Nat → List Gp → Prop) (L : List Nat) (R : List Gp) : Prop :=
  ∀ L0 R0, rp L0 R0 = rp L R → P L0 R0

theorem p_of_e {L : List Nat} {R : List Gp} (h : E P L R) : P L R := h L R rfl

@[simp] theorem e_t (L : List Nat) (R : List Gp) : E P L (t :: R) ↔ E P (2 :: L) R := Iff.rfl
@[simp] theorem e_o (L : List Nat) (R : List Gp) : E P L (o :: R) ↔ E P (bump L) R := Iff.rfl

include hn hh in
theorem e_next (L : List Nat) (R : List Gp)
    (h : match next L R with | none => True | some q => E P q.1 q.2) : E P L R := by
  intro L0 R0 h0
  have hx : next L0 R0 = next L R := by simp only [next, h0]
  cases hq : next L R with
  | none => exact hh _ _ (hx.trans hq)
  | some q => rw [hq] at h; exact hn _ _ _ _ (hx.trans hq) (p_of_e h)

include hn hh in
/-- A bounce from a wall: the left pass runs over all of `L` and writes onto `S`. -/
theorem e_w (L : List Nat) (S : List Gp)
    (h : match lp 0 L S with | none => True | some q => E P q.1 q.2) : E P L (w :: S) :=
  e_next hn hh L (w :: S) h

include hn hh in
/-- A bounce at the right frontier. -/
theorem e_nil (L : List Nat)
    (h : match lp 0 L [o] with | none => True | some q => E P q.1 q.2) : E P L [] :=
  e_next hn hh L [] h

/-! ## Bounces on token words

`T = 2`, `. = 4` (a clean block `2 1`), `D = 6` (damage `2 1 1`); lists are nearest the head
first, so the right end of a word is the head of its list. -/

set_option hygiene false in
/-- One bounce from a wall or the frontier, the left pass computed. -/
macro "bounce" : tactic =>
  `(tactic| ((first | apply e_w hn hh | apply e_nil hn hh) <;>
    simp only [lp, bump, List.replicate, List.cons_append, List.nil_append, List.append_nil,
      e_t, e_o, Nat.sub_zero, Nat.reduceMod, Nat.reduceDiv, Nat.reduceSub, Nat.reduceAdd,
      ite_true, ite_false, if_true, if_false, Nat.reduceEqDiff, Nat.succ_eq_add_one,
      Nat.zero_add]))

include hn hh in
/-- H2: damage behind a lone `2` eats two clean blocks a bounce and halts at the left end. -/
theorem h2 : ∀ (k : Nat) (S : List Gp), E P (2 :: 6 :: List.replicate k 4) (w :: S)
  | 0, S => by bounce
  | 1, S => by repeat bounce
  | k + 2, S => by
    bounce
    exact h2 k _

end Settle

/-! ## Runs stay positive -/

/-- Every run is at least 1 (at a left turn, runs are separated by single 0s). -/
def Pos (L : List Nat) : Prop := ∀ r ∈ L, 1 ≤ r

theorem pos_bump {L : List Nat} (h : Pos L) : Pos (bump L) := by
  cases L with
  | nil => intro r hr; simp [bump] at hr; omega
  | cons a L =>
    intro r hr
    simp only [bump, List.mem_cons] at hr
    rcases hr with rfl | hr
    · omega
    · exact h r (List.mem_cons_of_mem a hr)

theorem pos_rp : ∀ (L : List Nat) (R : List Gp), Pos L → Pos (rp L R).1
  | _, [], h => h
  | _, w :: _, h => h
  | L, o :: R, h => pos_rp (bump L) R (pos_bump h)
  | L, t :: R, h => pos_rp (2 :: L) R (by
      intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · omega
      · exact h r hr)

theorem pos_lp : ∀ (c : Nat) (L : List Nat) (acc : List Gp) (L' : List Nat) (R' : List Gp),
    Pos L → lp c L acc = some (L', R') → Pos L'
  | 0, [], acc, L', R', _, h => by
    simp only [lp, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    intro r hr; simp at hr; omega
  | _ + 1, [], _, _, _, _, h => by simp [lp] at h
  | c, r :: L, acc, L', R', hp, h => by
    have hL : Pos L := fun x hx => hp x (List.mem_cons_of_mem r hx)
    simp only [lp] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact pos_bump hL
    · split at h
      · exact pos_lp 0 L _ L' R' hL h
      · exact pos_lp 1 L _ L' R' hL h

theorem pos_next {L : List Nat} {R : List Gp} {L' : List Nat} {R' : List Gp} (hp : Pos L)
    (h : next L R = some (L', R')) : Pos L' :=
  pos_lp 0 _ _ L' R' (pos_rp L R hp) h

/-! ## The theorem -/

/-- Every left turn with positive runs halts or reaches the clean bouncer: any predicate closed
backward under bounces that holds at halts and on the clean bouncer holds everywhere. -/
theorem settles {P : List Nat → List Gp → Prop}
    (hn : ∀ L R L' R', next L R = some (L', R') → P L' R' → P L R)
    (hh : ∀ L R, next L R = none → P L R)
    (hc : ∀ k, P [2] (cleanR k)) :
    ∀ (L : List Nat) (R : List Gp), Pos L → P L R := by
  sorry

end Decidability.M4N2.Blocks.T3Model
