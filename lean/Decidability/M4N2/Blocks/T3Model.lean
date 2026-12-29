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

/-- What `b` clean blocks write in carry 0: `o t` each. -/
def otp : Nat → List Gp → List Gp
  | 0, acc => acc
  | b + 1, acc => otp b (o :: t :: acc)

theorem otp_succ (b : Nat) (acc : List Gp) : otp (b + 1) acc = o :: t :: otp b acc := by
  induction b generalizing acc with
  | zero => rfl
  | succ b ih => simp only [otp] at ih ⊢; rw [ih]

/-- Clean blocks in carry 0 pass, writing `o t` each. -/
theorem lp_dots (b : Nat) (M : List Nat) (acc : List Gp) :
    lp 0 (List.replicate b 4 ++ M) acc = lp 0 M (otp b acc) := by
  induction b generalizing acc with
  | zero => rfl
  | succ b ih => simp only [List.replicate_succ, List.cons_append, lp, otp]; exact ih _

/-- The right pass over `o t` pairs builds clean blocks. -/
theorem rp_otp (b : Nat) (L : List Nat) (X : List Gp) :
    rp (2 :: L) (otp b X) = rp (2 :: (List.replicate b 4 ++ L)) X := by
  induction b generalizing L with
  | zero => rfl
  | succ b ih =>
    rw [otp_succ]
    simp only [rp, bump]
    rw [ih (4 :: L)]
    simp [List.replicate_succ']

/-! ## Token words

A token word is a `List Bool`, nearest the head first: `true` is a clean block `2 1` (run 4),
`false` a lone `2` (run 2). An item word is a `List Bool` too: `true` the clean block, `false` a
pair of lone `2`s; these are what a carry-0 pass crosses without turning. -/

def tk : Bool → Nat
  | true => 4
  | false => 2

def enc (u : List Bool) : List Nat := u.map tk

def iflat : List Bool → List Bool
  | [] => []
  | true :: its => true :: iflat its
  | false :: its => false :: false :: iflat its

/-- What a carry-0 pass writes over an item word. -/
def iemit : List Bool → List Gp → List Gp
  | [], acc => acc
  | true :: its, acc => iemit its (o :: t :: acc)
  | false :: its, acc => iemit its (o :: w :: t :: acc)

@[simp] theorem enc_nil : enc [] = [] := rfl
@[simp] theorem enc_cons (b : Bool) (u : List Bool) : enc (b :: u) = tk b :: enc u := rfl
@[simp] theorem enc_append (u v : List Bool) : enc (u ++ v) = enc u ++ enc v := by
  simp [enc]
@[simp] theorem tk_true : tk true = 4 := rfl
@[simp] theorem tk_false : tk false = 2 := rfl
theorem enc_replicate (n : Nat) (b : Bool) : enc (List.replicate n b) = List.replicate n (tk b) := by
  simp [enc, List.map_replicate]

theorem iflat_append (a b : List Bool) : iflat (a ++ b) = iflat a ++ iflat b := by
  induction a with
  | nil => rfl
  | cons x a ih => cases x <;> simp [iflat, ih]

theorem iemit_append (a b : List Bool) (acc : List Gp) :
    iemit (a ++ b) acc = iemit b (iemit a acc) := by
  induction a generalizing acc with
  | nil => rfl
  | cons x a ih => cases x <;> simp [iemit, ih]

theorem iemit_dots (d : Nat) (acc : List Gp) : iemit (List.replicate d true) acc = otp d acc := by
  induction d generalizing acc with
  | zero => rfl
  | succ d ih => simp only [List.replicate_succ, iemit, otp]; exact ih _

/-- A carry-0 pass crosses items, writing `o t` per clean block and `o w t` per pair. -/
theorem lp_items (its : List Bool) (M : List Nat) (acc : List Gp) :
    lp 0 (enc (iflat its) ++ M) acc = lp 0 M (iemit its acc) := by
  induction its generalizing acc with
  | nil => rfl
  | cons x its ih =>
    cases x
    · simp only [iflat, enc_cons, tk_false, List.cons_append, lp, iemit]
      simpa using ih _
    · simp only [iflat, enc_cons, tk_true, List.cons_append, lp, iemit]
      simpa using ih _

/-- Every token word is items, then the blank, a lone `2`, or `2` before a clean block. -/
theorem split_items : ∀ u : List Bool, ∃ its : List Bool,
    u = iflat its ∨ u = iflat its ++ [false] ∨ ∃ x, u = iflat its ++ false :: true :: x
  | [] => ⟨[], .inl rfl⟩
  | [false] => ⟨[], .inr (.inl rfl)⟩
  | false :: true :: x => ⟨[], .inr (.inr ⟨x, rfl⟩)⟩
  | true :: u => by
    obtain ⟨its, h⟩ := split_items u
    refine ⟨true :: its, ?_⟩
    rcases h with h | h | ⟨x, h⟩
    · exact .inl (by simp [iflat, h])
    · exact .inr (.inl (by simp [iflat, h]))
    · exact .inr (.inr ⟨x, by simp [iflat, h]⟩)
  | false :: false :: u => by
    obtain ⟨its, h⟩ := split_items u
    refine ⟨false :: its, ?_⟩
    rcases h with h | h | ⟨x, h⟩
    · exact .inl (by simp [iflat, h])
    · exact .inr (.inl (by simp [iflat, h]))
    · exact .inr (.inr ⟨x, by simp [iflat, h]⟩)

/-- Every item word is clean blocks, or ends (far side) in a pair and clean blocks. -/
theorem split_last : ∀ its : List Bool,
    (∃ d, its = List.replicate d true) ∨ ∃ pre d, its = pre ++ false :: List.replicate d true
  | [] => .inl ⟨0, rfl⟩
  | x :: its => by
    rcases split_last its with ⟨d, rfl⟩ | ⟨pre, d, rfl⟩
    · cases x
      · exact .inr ⟨[], d, rfl⟩
      · exact .inl ⟨d + 1, rfl⟩
    · exact .inr ⟨x :: pre, d, rfl⟩

/-- The right pass over what a carry-0 pass wrote, from a fresh `2`: clean blocks, up to the
far-side pair, which leaves a wall. -/
theorem rp_iemit_dots (d : Nat) (L : List Nat) (Y : List Gp) :
    rp (2 :: L) (iemit (List.replicate d true) Y) = rp (2 :: (List.replicate d 4 ++ L)) Y := by
  rw [iemit_dots, rp_otp]

theorem rp_iemit_pair (pre : List Bool) (d : Nat) (L : List Nat) (Y : List Gp) :
    rp (2 :: L) (iemit (pre ++ false :: List.replicate d true) Y) =
      (4 :: (List.replicate d 4 ++ L), w :: t :: iemit pre Y) := by
  rw [iemit_append]
  simp only [iemit]
  rw [iemit_dots, rp_otp]
  simp [rp, bump]

theorem lp_end (its : List Bool) (acc : List Gp) :
    lp 0 (enc (iflat its)) acc = some ([2], iemit its acc) := by
  have := lp_items its [] acc
  simpa [lp] using this

theorem lp_halt (its : List Bool) (acc : List Gp) :
    lp 0 (enc (iflat its ++ [false])) acc = none := by
  rw [enc_append, lp_items]; rfl

theorem lp_turn (its x : List Bool) (acc : List Gp) :
    lp 0 (enc (iflat its ++ false :: true :: x)) acc =
      some (bump (enc x), t :: w :: t :: iemit its acc) := by
  rw [enc_append, lp_items]; rfl

theorem first_true : ∀ v : List Bool,
    (∃ m, v = List.replicate m false) ∨ ∃ m v', v = List.replicate m false ++ true :: v'
  | [] => .inl ⟨0, rfl⟩
  | true :: v => .inr ⟨0, v, rfl⟩
  | false :: v => by
    rcases first_true v with ⟨m, rfl⟩ | ⟨m, v', rfl⟩
    · exact .inl ⟨m + 1, rfl⟩
    · exact .inr ⟨m + 1, v', rfl⟩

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

theorem e_rp {L L' : List Nat} {R R' : List Gp} (h : rp L R = rp L' R') :
    E P L R ↔ E P L' R' := by
  unfold E; rw [h]

theorem e_otp (b : Nat) (L : List Nat) (X : List Gp) :
    E P (2 :: L) (otp b X) ↔ E P (2 :: (List.replicate b 4 ++ L)) X :=
  e_rp (rp_otp b L X)

theorem e_iemit_dots (d : Nat) (L : List Nat) (Y : List Gp) :
    E P (2 :: L) (iemit (List.replicate d true) Y) ↔ E P (2 :: (List.replicate d 4 ++ L)) Y :=
  e_rp (rp_iemit_dots d L Y)

theorem e_iemit_pair (pre : List Bool) (d : Nat) (L : List Nat) (Y : List Gp) :
    E P (2 :: L) (iemit (pre ++ false :: List.replicate d true) Y) ↔
      E P (4 :: (List.replicate d 4 ++ L)) (w :: t :: iemit pre Y) :=
  e_rp (rp_iemit_pair pre d L Y)

/-- Computes left passes and right-pass rewrites on explicit lists. -/
macro "lpsimp" : tactic =>
  `(tactic| simp only [lp, bump, List.replicate, List.cons_append, List.nil_append,
    List.append_nil, e_t, e_o, Nat.sub_zero, Nat.reduceMod, Nat.reduceDiv, Nat.reduceSub,
    Nat.reduceAdd, ite_true, ite_false, if_true, if_false, Nat.reduceEqDiff,
    Nat.succ_eq_add_one, Nat.zero_add, enc_cons, enc_nil, tk_true, tk_false])

set_option hygiene false in
/-- One bounce from a wall or the frontier, the left pass computed. -/
macro "bounce" : tactic =>
  `(tactic| ((first | apply e_w hn hh | apply e_nil hn hh) <;> lpsimp))

include hn hh in
/-- H2: damage behind a lone `2` eats two clean blocks a bounce and halts at the left end. -/
theorem h2 : ∀ (k : Nat) (S : List Gp), E P (2 :: 6 :: List.replicate k 4) (w :: S)
  | 0, S => by bounce
  | 1, S => by repeat bounce
  | k + 2, S => by
    bounce
    exact h2 k _

include hn hh in
/-- H1: `.^c T .^b | S` with `c >= 2` halts. -/
theorem h1 (b c : Nat) (S : List Gp) :
    E P (List.replicate b 4 ++ 2 :: List.replicate (c + 2) 4) (w :: S) := by
  apply e_w hn hh
  rw [lp_dots]
  simp only [lp, bump, List.replicate_succ, Nat.reduceMod, Nat.reduceDiv, Nat.reduceSub,
    Nat.sub_zero, ite_true, ite_false, Nat.reduceEqDiff, List.cons_append, List.nil_append, e_t,
    Nat.succ_eq_add_one, Nat.zero_add, List.replicate]
  exact h2 hn hh c _

include hn hh in
/-- H4: `.^k | T T | S` with `k >= 2` halts. -/
theorem h4 (k : Nat) (S : List Gp) :
    E P (List.replicate (k + 2) 4) (w :: t :: t :: w :: S) := by
  apply e_w hn hh
  have : List.replicate (k + 2) 4 = List.replicate (k + 2) 4 ++ [] := by simp
  rw [this, lp_dots]
  simp only [lp]
  rw [e_otp]
  simp only [e_t]
  bounce
  exact h2 hn hh k _

include hn hh in
/-- The sweep: damage behind a lone `2` moves left through lone `2`s, one a bounce. -/
theorem sweep : ∀ (j : Nat) (M : List Nat) (S : List Gp),
    E P (2 :: bump M) (w :: (List.replicate j t ++ S)) →
      E P (2 :: bump (List.replicate j 2 ++ M)) (w :: S)
  | 0, _, _, h => h
  | j + 1, M, S, h => by
    bounce
    apply sweep j M (t :: S)
    simpa [List.replicate_succ'] using h

include hn hh in
/-- H3: damage behind `U' 2`, with `U'` starting (far side) with two clean blocks, halts. -/
theorem h3 : ∀ (n : Nat) (v : List Bool), v.length ≤ n → ∀ S : List Gp,
    E P (2 :: bump (enc (v ++ [true, true]))) (w :: S) := by
  intro n
  induction n with
  | zero =>
    intro v hv S
    obtain rfl : v = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hv)
    exact h2 hn hh 1 S
  | succ n ih =>
    intro v hv S
    rcases first_true v with ⟨m, rfl⟩ | ⟨m, v', rfl⟩
    · have := sweep hn hh m [4, 4] S (h2 hn hh 1 _)
      simpa [enc_replicate] using this
    · have e0 : enc (List.replicate m false ++ true :: v' ++ [true, true]) =
          List.replicate m 2 ++ 4 :: enc (v' ++ [true, true]) := by simp [enc_replicate]
      rw [e0]
      apply sweep hn hh m
      generalize List.replicate m t ++ S = S1
      have hv' : v'.length ≤ n := by simp at hv; omega
      match v', hv' with
      | [], _ => bounce; exact h2 hn hh 0 _
      | true :: v'', hv'' =>
        bounce
        exact ih v'' (by simp at hv''; omega) _
      | false :: v'', hv'' =>
        bounce
        generalize hX : (o :: w :: t :: t :: w :: t :: S1) = X
        rcases split_items v'' with ⟨its, rfl | rfl | ⟨x, rfl⟩⟩
        · -- all items: the pass reaches the left end
          have e1 : enc (iflat its ++ [true, true]) = enc (iflat (its ++ [true, true])) := by
            simp [iflat_append, iflat]
          rw [e1, lp_end]
          rcases split_last its with ⟨d, rfl⟩ | ⟨pre, d, rfl⟩
          · have e2 : List.replicate d true ++ [true, true] = List.replicate (d + 2) true := by
              simp [List.replicate_succ']
            rw [e2]; dsimp only
            rw [e_iemit_dots, ← hX, e_o]
            have := h4 hn hh (d + 1) (t :: S1)
            simpa [bump, List.replicate_succ] using this
          · have e2 : pre ++ false :: List.replicate d true ++ [true, true] =
                pre ++ false :: List.replicate (d + 2) true := by
              simp [List.replicate_succ']
            rw [e2]; dsimp only
            rw [e_iemit_pair]
            apply e_w hn hh
            have e3 : 4 :: (List.replicate (d + 2) 4 ++ []) = List.replicate (d + 3) 4 ++ [] := by
              simp [List.replicate_succ]
            rw [e3, lp_dots]
            simp only [lp]
            rw [e_otp, e_t]
            rcases split_last pre with ⟨e, rfl⟩ | ⟨pre', e, rfl⟩
            · rw [e_iemit_dots, ← hX, e_o]
              have := h1 hn hh (e + 1) (d + 1) (t :: t :: w :: t :: S1)
              simpa [bump, List.replicate_succ] using this
            · rw [e_iemit_pair]
              have := h1 hn hh (e + 1) (d + 1) (t :: iemit pre' X)
              simpa [List.replicate_succ] using this
        · -- the far side is a lone 2: the pass turns at the first of the two clean blocks
          have e1 : enc (iflat its ++ [false] ++ [true, true]) =
              enc (iflat its ++ false :: true :: [true]) := by simp
          rw [e1, lp_turn]
          exact h2 hn hh 0 _
        · have e1 : enc (iflat its ++ false :: true :: x ++ [true, true]) =
              enc (iflat its ++ false :: true :: (x ++ [true, true])) := by simp
          rw [e1, lp_turn]
          exact ih x (by simp at hv''; omega) _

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
