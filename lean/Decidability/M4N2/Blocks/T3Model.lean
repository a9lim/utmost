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

theorem iflat_rep_true (d : Nat) : iflat (List.replicate d true) = List.replicate d true := by
  induction d with
  | zero => rfl
  | succ d ih => simp [List.replicate_succ, iflat, ih]

theorem iflat_rep_false (k : Nat) :
    iflat (List.replicate k false) = List.replicate (2 * k) false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, iflat, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    simp [List.replicate_succ]

/-- No item word ends (far side) in a lone `2` behind a clean block. -/
theorem iflat_ne_tf : ∀ (its z : List Bool), iflat its ≠ z ++ [true, false]
  | [], z, h => by cases z <;> simp [iflat] at h
  | true :: its, [], h => by
    simp only [iflat, List.nil_append, List.cons.injEq, true_and] at h
    cases its with
    | nil => simp [iflat] at h
    | cons x its => cases x <;> simp [iflat] at h
  | true :: its, x :: z, h => by
    simp only [iflat, List.cons_append, List.cons.injEq] at h
    exact iflat_ne_tf its z h.2
  | false :: its, [], h => by simp [iflat] at h
  | false :: its, [_], h => by simp [iflat] at h
  | false :: its, _ :: _ :: z, h => by
    simp only [iflat, List.cons_append, List.cons.injEq] at h
    exact iflat_ne_tf its z h.2.2

theorem otp_cleanR (a : Nat) : otp a [o] = cleanR a := by
  induction a with
  | zero => rfl
  | succ a ih => rw [otp_succ, ih]; rfl

/-- The escapes of a word whose far side is a clean block (nearest first; `B` the word, `B'`
the word it leaves before the untouched tail). -/
def EscD (B B' : List Bool) : Prop :=
  (∃ a, B = List.replicate (a + 1) true ∧ B' = false :: List.replicate (a + 1) true) ∨
  (∃ a b, B = List.replicate b true ++ false :: false :: List.replicate (a + 1) true ∧
    B' = false :: (List.replicate b true ++ false :: List.replicate (a + 2) true)) ∨
  (∃ b, B = List.replicate b true ++ [false, true] ∧
    B' = false :: (List.replicate b true ++ [false, false, true])) ∨
  (∃ b c, B = List.replicate b true ++ false :: false :: (List.replicate c true ++ [false, true]) ∧
    B' = false :: (List.replicate b true ++ false :: (List.replicate (c + 1) true ++
      [false, true, true])))

theorem escD_img {B B' : List Bool} (h : EscD B B') : ∃ v, B' = false :: (v ++ [true]) := by
  rcases h with ⟨a, -, rfl⟩ | ⟨a, b, -, rfl⟩ | ⟨b, -, rfl⟩ | ⟨b, c, -, rfl⟩
  · exact ⟨List.replicate a true, by simp [List.replicate_succ']⟩
  · exact ⟨List.replicate b true ++ false :: List.replicate (a + 1) true,
      by simp [List.replicate_succ']⟩
  · exact ⟨List.replicate b true ++ [false, false], by simp⟩
  · exact ⟨List.replicate b true ++ false :: (List.replicate (c + 1) true ++ [false, true]),
      by simp⟩

/-! ## Gap streams and the carry pass over general runs -/

/-- A gap stream the left pass writes: every `o` straight after a `t`, ending in a `t` (`b`: the
gap before was a `t`). -/
def gd : Bool → List Gp → Prop
  | b, [] => b = true
  | _, t :: G => gd true G
  | true, o :: G => gd false G
  | false, o :: _ => False
  | _, w :: G => gd false G

theorem gd_mono : ∀ {G : List Gp}, gd false G → gd true G
  | [], h => by cases h
  | t :: _, h => h
  | o :: _, h => h.elim
  | w :: _, h => h

theorem gd_rep_t (n : Nat) (b : Bool) (X : List Gp) :
    gd b (List.replicate (n + 1) t ++ X) ↔ gd true X := by
  induction n generalizing b with
  | zero => exact Iff.rfl
  | succ n ih => exact ih true

theorem gd_iemit (its : List Bool) {G : List Gp} (h : gd true G) : gd true (iemit its G) := by
  induction its generalizing G with
  | nil => exact h
  | cons x its ih => cases x <;> exact ih h

theorem iemit_append_tail (its : List Bool) (X S : List Gp) :
    iemit its (X ++ S) = iemit its X ++ S := by
  induction its generalizing X with
  | nil => rfl
  | cons x its ih =>
    cases x
    · simp only [iemit]; exact ih (o :: w :: t :: X)
    · simp only [iemit]; exact ih (o :: t :: X)

/-- Runs of a word written by passes: even, at least 2. -/
def EvenPos (L : List Nat) : Prop := ∀ r ∈ L, 2 ≤ r ∧ r % 2 = 0

theorem evenpos_bump {L : List Nat} (h : EvenPos L) : EvenPos (bump L) := by
  cases L with
  | nil => intro r hr; simp [bump] at hr; exact ⟨by omega, by omega⟩
  | cons a L =>
    intro r hr
    simp only [bump, List.mem_cons] at hr
    rcases hr with rfl | hr
    · have := h a (by simp); exact ⟨by omega, by omega⟩
    · exact h r (by simp [hr])

theorem evenpos_rp : ∀ (L : List Nat) (R : List Gp), EvenPos L → EvenPos (rp L R).1
  | _, [], h => h
  | _, w :: _, h => h
  | L, o :: R, h => evenpos_rp (bump L) R (evenpos_bump h)
  | L, t :: R, h => evenpos_rp (2 :: L) R (by
      intro r hr
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact ⟨by omega, by omega⟩
      · exact h r hr)

theorem evenpos_enc (u : List Bool) : EvenPos (enc u) := by
  intro r hr
  simp only [enc, List.mem_map] at hr
  obtain ⟨b, -, rfl⟩ := hr
  cases b <;> simp [tk]

theorem rp_rep_t (n : Nat) (L : List Nat) (X : List Gp) :
    rp L (List.replicate n t ++ X) = rp (List.replicate n 2 ++ L) X := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    simp only [rp]
    rw [ih, List.replicate_succ' (n := n) (a := 2), List.append_assoc]
    rfl

theorem rp_o_rep (p : Nat) (L : List Nat) (X : List Gp) :
    rp (List.replicate (p + 1) 2 ++ L) (o :: X) = rp (4 :: (List.replicate p 2 ++ L)) X := by
  simp [List.replicate_succ, rp, bump]

/-- A carry-0 stretch of the left pass since the last wall it wrote: read back after `p + 1`
lone `2`s, it gives items, a clean block and `p` lone `2`s; and it keeps a stream good. -/
def Inv0 (A : List Gp) : Prop :=
  (∃ its : List Bool, ∀ (L : List Nat) (R : List Gp) (p : Nat),
    rp L (List.replicate (p + 1) t ++ (A ++ w :: R)) =
      (enc (iflat its ++ true :: List.replicate p false) ++ L, w :: R)) ∧
  (∀ G, gd false G → gd true (A ++ w :: G))

theorem inv0_base (e : Nat) (he : e % 2 = 0) : Inv0 (o :: List.replicate e t) := by
  refine ⟨⟨List.replicate (e / 2) false, fun L R p => ?_⟩, fun G hG => ?_⟩
  · rw [rp_rep_t, List.cons_append, rp_o_rep, rp_rep_t, iflat_rep_false,
      show 2 * (e / 2) = e by omega]
    simp [rp, enc_replicate]
  · cases e with
    | zero => exact hG
    | succ e => exact (gd_rep_t e false _).2 hG

theorem inv0_step (q : Nat) (A : List Gp) (hq : q % 2 = 1) (hA : Inv0 A) :
    Inv0 (o :: (List.replicate q t ++ A)) := by
  obtain ⟨⟨its, hits⟩, hg⟩ := hA
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  refine ⟨⟨its ++ true :: List.replicate (q / 2) false, fun L R p => ?_⟩, fun G hG => ?_⟩
  · rw [rp_rep_t, List.cons_append, rp_o_rep, List.append_assoc, hits, iflat_append]
    simp only [iflat, iflat_rep_false, show 2 * (q / 2) = q by omega]
    simp [enc_replicate]
  · simp only [List.cons_append, List.append_assoc]
    exact (gd_rep_t q false _).2 (hg G hG)

theorem inv0_turn {A : List Gp} (hA : Inv0 A) (q : Nat) (hq : q % 2 = 0) (hq2 : 2 ≤ q) :
    ∃ its : List Bool, ∀ (L : List Nat) (R : List Gp),
      rp L (List.replicate q t ++ (A ++ w :: R)) = (enc (iflat its ++ [false]) ++ L, w :: R) := by
  obtain ⟨⟨its, hits⟩, -⟩ := hA
  obtain ⟨k, rfl⟩ : ∃ k, q = 2 * k + 2 := ⟨(q - 2) / 2, by omega⟩
  refine ⟨its ++ true :: List.replicate k false, fun L R => ?_⟩
  rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, hits, iflat_append]
  simp [iflat, iflat_rep_false, List.replicate_succ', enc_replicate]

theorem inv0_end {A : List Gp} (hA : Inv0 A) :
    ∃ u : List Bool, ∀ R, rp [2] (A ++ w :: R) = (enc (u ++ [true]), w :: R) := by
  obtain ⟨⟨its, hits⟩, -⟩ := hA
  refine ⟨iflat its, fun R => ?_⟩
  have := hits [] R 0
  simpa [rp] using this

/-- The gaps a carry-0 stretch writes before any wall: `o t^a` per run passed. -/
def chain : List Nat → List Gp
  | [] => []
  | a :: as => o :: (List.replicate a t ++ chain as)

def AllOdd (as : List Nat) : Prop := ∀ a ∈ as, a % 2 = 1

theorem allOdd_tail {a : Nat} {as : List Nat} (h : AllOdd (a :: as)) : AllOdd as :=
  fun x hx => h x (by simp [hx])

theorem gd_chain : ∀ (as : List Nat), AllOdd as → gd true (chain as)
  | [], _ => rfl
  | a :: as, h => by
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by have := h a (by simp); omega⟩
    show gd false (List.replicate (a' + 1) t ++ chain as)
    exact (gd_rep_t a' false _).2 (gd_chain as (allOdd_tail h))

theorem w_nmem_rep (n : Nat) : w ∉ List.replicate n t := by
  simp [List.mem_replicate]

theorem w_nmem_chain : ∀ as : List Nat, w ∉ chain as
  | [] => by simp [chain]
  | a :: as => by
    simp only [chain, List.mem_cons, List.mem_append, not_or]
    exact ⟨by decide, w_nmem_rep a, w_nmem_chain as⟩

theorem rp_wfree_append : ∀ (L : List Nat) (X S : List Gp), w ∉ X →
    rp L (X ++ S) = rp (rp L X).1 S
  | _, [], _, _ => rfl
  | _, w :: _, _, h => absurd (List.mem_cons_self ..) h
  | L, o :: X, S, h => rp_wfree_append (bump L) X S (fun hx => h (List.mem_cons_of_mem _ hx))
  | L, t :: X, S, h => rp_wfree_append (2 :: L) X S (fun hx => h (List.mem_cons_of_mem _ hx))

theorem evenpos_two {L : List Nat} (h : EvenPos L) : EvenPos (2 :: L) := by
  intro r hr
  simp only [List.mem_cons] at hr
  rcases hr with rfl | hr
  · exact ⟨by omega, by omega⟩
  · exact h r hr

/-- At the right frontier, a carry-0 stretch is read back as items, a clean block, and lone
`2`s. -/
theorem chain_parse_o : ∀ (as : List Nat), AllOdd as → ∀ (L : List Nat) (p : Nat),
    ∃ its : List Bool, rp L (List.replicate (p + 1) t ++ (chain as ++ [o])) =
      (enc (iflat its ++ true :: List.replicate p false) ++ L, [])
  | [], _, L, p => ⟨[], by
      rw [rp_rep_t]
      simp only [chain, List.nil_append]
      rw [rp_o_rep]
      simp [rp, enc_replicate, iflat]⟩
  | a :: as, h, L, p => by
    obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by have := h a (by simp); omega⟩
    obtain ⟨its, hits⟩ := chain_parse_o as (allOdd_tail h) (4 :: (List.replicate p 2 ++ L)) (2 * k)
    refine ⟨its ++ true :: List.replicate k false, ?_⟩
    rw [rp_rep_t]
    simp only [chain, List.cons_append]
    rw [rp_o_rep, List.append_assoc, hits]
    simp [iflat_append, iflat, iflat_rep_false, enc_replicate]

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

/-- One bounce from the word `L` behind a wall, writing onto `S`; also the bounce at the right
frontier when `S = [o]`. -/
abbrev E' (P : List Nat → List Gp → Prop) (L : List Nat) (S : List Gp) : Prop :=
  match lp 0 L S with
  | none => True
  | some q => E P q.1 q.2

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
theorem e_w (L : List Nat) (S : List Gp) (h : E' P L S) : E P L (w :: S) :=
  e_next hn hh L (w :: S) h

include hn hh in
/-- A bounce at the right frontier. -/
theorem e_nil (L : List Nat) (h : E' P L [o]) : E P L [] :=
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
  `(tactic| simp only [E', lp, bump, List.replicate, List.cons_append, List.nil_append,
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
theorem h1' (b c : Nat) (S : List Gp) :
    E' P (List.replicate b 4 ++ 2 :: List.replicate (c + 2) 4) S := by
  unfold E'
  rw [lp_dots]
  simp only [lp, bump, List.replicate_succ, Nat.reduceMod, Nat.reduceDiv, Nat.reduceSub,
    Nat.sub_zero, ite_true, ite_false, Nat.reduceEqDiff, List.cons_append, List.nil_append, e_t,
    Nat.succ_eq_add_one, Nat.zero_add, List.replicate]
  exact h2 hn hh c _

include hn hh in
theorem h1 (b c : Nat) (S : List Gp) :
    E P (List.replicate b 4 ++ 2 :: List.replicate (c + 2) 4) (w :: S) :=
  e_w hn hh _ _ (h1' hn hh b c S)

include hn hh in
/-- H4: `.^k | T T | S` with `k >= 2` halts. -/
theorem h4 (k : Nat) (S : List Gp) :
    E P (List.replicate (k + 2) 4) (w :: t :: t :: w :: S) := by
  apply e_w hn hh
  unfold E'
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
            unfold E'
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

include hn hh in
/-- A clean block behind a lone `2` at the head: `T | T 0` leaves `. T T`. -/
theorem msw0 (X : List Gp) (h : E P [2, 2, 4] X) : E P [2, 2] (w :: X) := by
  bounce; bounce; exact h

/-- After a pass reaches the left end, the items it wrote are read back from the far side: clean
blocks join the word, and the first pair leaves a wall. -/
theorem restart (L : List Nat) (its : List Bool) (S : List Gp)
    (h1 : ∀ d, its = List.replicate d true → E P (2 :: (List.replicate d 4 ++ L)) S)
    (h2 : ∀ pre d, its = pre ++ false :: List.replicate d true →
      E P (List.replicate (d + 1) 4 ++ L) (w :: t :: iemit pre S)) :
    E P (2 :: L) (iemit its S) := by
  rcases split_last its with ⟨d, rfl⟩ | ⟨pre, d, rfl⟩
  · rw [e_iemit_dots]; exact h1 d rfl
  · rw [e_iemit_pair]; simpa [List.replicate_succ] using h2 pre d rfl

include hn hh in
/-- `.T T .^b | S` leaves `..T .^b T`. -/
theorem tdd' (b : Nat) (X : List Gp) (h : E P (2 :: (List.replicate b 4 ++ [2, 4, 4])) X) :
    E' P (List.replicate b 4 ++ [2, 2, 4]) X := by
  unfold E'
  rw [lp_dots]
  lpsimp
  bounce
  rw [e_otp]; exact h

include hn hh in
/-- Words whose far side is two clean blocks: escapes run through a restart. -/
theorem t1_core (u : List Bool) (Tail : List Gp)
    (h : ∀ its, u = iflat its → E P [2, 4, 4] (iemit its Tail)) :
    E' P (enc (u ++ [true, true])) Tail := by
  unfold E'
  rcases split_items u with ⟨its, rfl | rfl | ⟨x, rfl⟩⟩
  · rw [enc_append, lp_items]
    lpsimp
    exact h its rfl
  · rw [List.append_assoc, enc_append, lp_items]
    lpsimp
    exact h2 hn hh 0 _
  · simp only [List.append_assoc, List.cons_append]
    rw [lp_turn]
    dsimp only
    rw [e_t]
    exact h3 hn hh _ x (Nat.le_refl _) _

include hn hh in
/-- `..T .` on the far side halts. -/
theorem t1h (z : List Bool) (Tail : List Gp) :
    E' P (enc (z ++ [true, false] ++ [true, true])) Tail :=
  t1_core hn hh _ Tail (fun its h => absurd h.symm (iflat_ne_tf its z))

include hn hh in
theorem t1h' (z : List Bool) (L : List Nat) (hL : L = enc z ++ [4, 2, 4, 4]) (Tail : List Gp) :
    E' P L Tail := by
  subst hL
  have := t1h hn hh z Tail
  simpa [enc_append] using this

include hn hh in
/-- Words whose far side is `. T`. -/
theorem t2_core (u : List Bool) (Tail : List Gp)
    (h1 : ∀ its, u = iflat its → E P [2, 2, 2, 4] (iemit its Tail))
    (h2 : ∀ its, u = iflat its ++ [false] → E P [2, 2, 4, 4] (iemit its Tail))
    (h3 : ∀ its x, u = iflat its ++ false :: true :: x →
      E P (2 :: bump (enc (x ++ [false, true]))) (w :: t :: iemit its Tail)) :
    E' P (enc (u ++ [false, true])) Tail := by
  unfold E'
  rcases split_items u with ⟨its, rfl | rfl | ⟨x, rfl⟩⟩
  · rw [lp_turn]
    dsimp only
    simp only [enc_nil, bump, e_t]
    apply msw0 hn hh
    rw [e_t]
    exact h1 its rfl
  · rw [show (iflat its ++ [false]) ++ [false, true] = iflat (its ++ [false]) ++ [true] by
      simp [iflat_append, iflat]]
    rw [enc_append, lp_items, iemit_append]
    lpsimp
    simp only [iemit]
    bounce
    exact h2 its rfl
  · simp only [List.append_assoc, List.cons_append]
    rw [lp_turn]
    dsimp only
    rw [e_t]
    exact h3 its x rfl

include hn hh in
/-- The restart after `. T` with all its lone `2`s paired. -/
theorem t2r1 (its : List Bool) (Tail : List Gp)
    (hA : ∀ d, its = List.replicate d true → E P (2 :: (List.replicate d 4 ++ [2, 2, 4])) Tail)
    (hB : ∀ e d, its = List.replicate e true ++ false :: List.replicate d true →
      E P (2 :: (List.replicate e 4 ++ 2 :: (List.replicate (d + 1) 4 ++ [2, 4, 4]))) Tail) :
    E P [2, 2, 2, 4] (iemit its Tail) := by
  apply restart [2, 2, 4] its Tail hA
  intro pre d hd
  apply e_w hn hh
  apply tdd' hn hh
  rw [e_t]
  refine restart (2 :: (List.replicate (d + 1) 4 ++ [2, 4, 4])) pre Tail ?_ ?_
  · intro e he
    subst hd he
    exact hB e d rfl
  · intro pre' e _
    apply e_w hn hh
    exact t1h' hn hh (List.replicate (e + 1) true ++ false :: List.replicate d true) _
      (by simp [enc_replicate, List.replicate_succ']) _

include hn hh in
/-- The restart after `. T T`. -/
theorem t2r2 (its : List Bool) (Tail : List Gp)
    (hA : ∀ d, its = List.replicate d true → E P (2 :: (List.replicate d 4 ++ [2, 4, 4])) Tail) :
    E P [2, 2, 4, 4] (iemit its Tail) := by
  apply restart [2, 4, 4] its Tail hA
  intro pre d _
  exact e_w hn hh _ _ (h1' hn hh (d + 1) 0 _)

include hn hh in
/-- H3': damage behind `U' 2`, with `U'` starting (far side) with `. T`, halts. -/
theorem h3' : ∀ (n : Nat) (v : List Bool), v.length ≤ n → ∀ S : List Gp,
    E P (2 :: bump (enc (v ++ [false, true]))) (w :: S) := by
  intro n
  induction n with
  | zero =>
    intro v hv S
    obtain rfl : v = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hv)
    have := sweep hn hh 1 [4] S (h2 hn hh 0 _)
    simpa using this
  | succ n ih =>
    intro v hv S
    rcases first_true v with ⟨m, rfl⟩ | ⟨m, v', rfl⟩
    · have := sweep hn hh (m + 1) [4] S (h2 hn hh 0 _)
      simpa [enc_replicate, List.replicate_succ'] using this
    · have e0 : enc (List.replicate m false ++ true :: v' ++ [false, true]) =
          List.replicate m 2 ++ 4 :: enc (v' ++ [false, true]) := by simp [enc_replicate]
      rw [e0]
      apply sweep hn hh m
      generalize List.replicate m t ++ S = S1
      have hv' : v'.length ≤ n := by simp at hv; omega
      match v', hv' with
      | [], _ =>
        bounce
        exact h4 hn hh 0 _
      | true :: v'', hv'' =>
        bounce
        exact ih v'' (by simp at hv''; omega) _
      | false :: v'', hv'' =>
        apply e_w hn hh
        lpsimp
        apply t2_core hn hh v''
        · intro its _
          apply t2r1 hn hh its
          · intro d _
            rw [e_o]
            simp only [bump]
            rw [show (4 :: (List.replicate d 4 ++ [2, 2, 4])) =
              List.replicate (d + 1) 4 ++ [2, 2, 4] by simp [List.replicate_succ]]
            apply e_w hn hh
            apply tdd' hn hh
            simp only [e_t]
            apply e_w hn hh
            exact t1h' hn hh ([false, false, false] ++ List.replicate d true) _
              (by simp [enc_replicate, List.replicate_succ']) _
          · intro e d _
            rw [e_o]
            simp only [bump]
            apply e_w hn hh
            exact t1h' hn hh (true :: (List.replicate e true ++ false :: List.replicate d true)) _
              (by simp [enc_replicate, List.replicate_succ']) _
        · intro its _
          apply t2r2 hn hh its
          intro d _
          rw [e_o]
          simp only [bump]
          apply e_w hn hh
          have := h1' hn hh (d + 1) 0 (t :: t :: w :: t :: S1)
          simpa [List.replicate_succ] using this
        · intro its x hx
          subst hx
          exact ih x (by simp at hv''; omega) _

include hn hh in
/-- T12: a word whose far side is a clean block halts or leaves one of the `EscD` images. -/
theorem t12 (u : List Bool) (Tail : List Gp)
    (h : ∀ B', EscD (u ++ [true]) B' → E P (enc B') Tail) : E' P (enc (u ++ [true])) Tail := by
  rcases List.eq_nil_or_concat u with rfl | ⟨u', x, rfl⟩
  · lpsimp
    exact h [false, true] (Or.inl ⟨0, rfl, rfl⟩)
  · rw [List.concat_eq_append]
    cases x
    · rw [List.append_assoc, show [false] ++ [true] = [false, true] from rfl]
      apply t2_core hn hh u'
      · intro its hu
        subst hu
        apply t2r1 hn hh its
        · intro d hd
          subst hd
          have := h _ (Or.inr (Or.inr (Or.inl ⟨d, by simp [iflat_rep_true], rfl⟩)))
          simpa [enc_replicate] using this
        · intro e d hd
          subst hd
          have := h _ (Or.inr (Or.inr (Or.inr ⟨e, d, by
            simp [iflat_append, iflat, iflat_rep_true], rfl⟩)))
          simpa [enc_replicate] using this
      · intro its hu
        subst hu
        apply t2r2 hn hh its
        intro d hd
        subst hd
        have := h _ (Or.inr (Or.inl ⟨0, d, by simp [iflat_rep_true], rfl⟩))
        simpa [enc_replicate] using this
      · intro its x _
        exact h3' hn hh _ x (Nat.le_refl _) _
    · rw [List.append_assoc, show [true] ++ [true] = [true, true] from rfl]
      apply t1_core hn hh u'
      intro its hu
      subst hu
      refine restart [4, 4] its Tail ?_ ?_
      · intro d hd
        subst hd
        have := h _ (Or.inl ⟨d + 1, by simp [iflat_rep_true, List.replicate_succ'], rfl⟩)
        simpa [enc_replicate, List.replicate_succ'] using this
      · intro pre d hd
        subst hd
        apply e_w hn hh
        unfold E'
        rw [show List.replicate (d + 1) 4 ++ [4, 4] = List.replicate (d + 3) 4 ++ [] by
          simp [List.replicate_succ']]
        rw [lp_dots]
        simp only [lp]
        rw [e_otp, e_t]
        refine restart (2 :: (List.replicate (d + 3) 4 ++ [])) pre Tail ?_ ?_
        · intro e he
          subst he
          have := h _ (Or.inr (Or.inl ⟨d + 1, e, by
            simp [iflat_append, iflat, iflat_rep_true, List.replicate_succ'], rfl⟩))
          simpa [enc_replicate] using this
        · intro pre' e _
          have := h1' hn hh (e + 1) (d + 1) (t :: iemit pre' Tail)
          exact e_w hn hh _ _ (by simpa using this)

include hn hc in
/-- The clean bouncer at the right frontier. -/
theorem e_clean (a : Nat) : E P (List.replicate a 4) [] := by
  intro L0 R0 h0
  apply hn L0 R0 [2] (cleanR a) _ (hc a)
  simp only [next, h0, rp, acc0]
  have := lp_dots a [] [o]
  simp only [List.append_nil] at this
  rw [this, otp_cleanR]
  rfl

include hn hh hc in
/-- WF: a word whose far side is a clean block, at the right frontier, settles. -/
theorem wf (u : List Bool) : E P (enc (u ++ [true])) [] := by
  apply e_nil hn hh
  apply t12 hn hh u [o]
  intro B' hB'
  rcases hB' with ⟨a, -, rfl⟩ | ⟨a, b, -, rfl⟩ | ⟨b, -, rfl⟩ | ⟨b, c, -, rfl⟩
  · rw [e_o]
    have := e_clean hn hc (a + 2)
    simpa [enc_replicate, bump, List.replicate_succ] using this
  · rw [e_o]
    apply e_nil hn hh
    have := h1' hn hh (b + 1) a [o]
    simpa [enc_replicate, bump, List.replicate_succ] using this
  · rw [e_o]
    apply e_nil hn hh
    have := tdd' hn hh (b + 1) [o] (by
      rw [e_o]
      apply e_nil hn hh
      have := h1' hn hh (b + 2) 0 [o]
      simpa [bump, List.replicate_succ] using this)
    simpa [enc_replicate, bump, List.replicate_succ] using this
  · rw [e_o]
    apply e_nil hn hh
    exact t1h' hn hh (true :: (List.replicate b true ++ false :: List.replicate c true)) _
      (by simp [enc_replicate, bump, List.replicate_succ']) _

/-! ## General runs: the merge, the descent, the first pass -/

/-- `E P` on every word a resolution can leave: a lone `2` at the head, a clean block far. -/
abbrev DC (P : List Nat → List Gp → Prop) (S : List Gp) : Prop :=
  ∀ v : List Bool, E P (enc (false :: (v ++ [true]))) S

theorem e_rpw {L L' : List Nat} {R S : List Gp} (h : rp L R = (L', w :: S)) :
    E P L R ↔ E P L' (w :: S) := e_rp (h.trans rfl)

abbrev Ep (P : List Nat → List Gp → Prop) (x : Option (List Nat × List Gp)) : Prop :=
  match x with
  | none => True
  | some q => E P q.1 q.2

include hn hh in
/-- The merge: a dot-ended word followed by a good stream resolves wall by wall. -/
theorem ml : ∀ (G : List Gp) (b : Bool) (u : List Bool) (S : List Gp), gd b G →
    (b = true → ∃ u', u = false :: u') → DC P S → E P (enc (u ++ [true])) (G ++ S)
  | [], b, u, S, hG, hb, hS => by
    obtain ⟨u', rfl⟩ := hb hG
    exact hS u'
  | t :: G, _, u, S, hG, _, hS => by
    rw [List.cons_append, e_t]
    exact ml G true (false :: u) S hG (fun _ => ⟨u, rfl⟩) hS
  | o :: G, b, u, S, hG, hb, hS => by
    cases b
    · exact hG.elim
    · obtain ⟨u', rfl⟩ := hb rfl
      simp only [List.cons_append]
      rw [e_o]
      exact ml G false (true :: u') S hG (fun h => by cases h) hS
  | w :: G, _, u, S, hG, _, hS => by
    rw [List.cons_append]
    apply e_w hn hh
    apply t12 hn hh u (G ++ S)
    intro B' hB'
    obtain ⟨v, rfl⟩ := escD_img hB'
    exact ml G true (false :: v) S (gd_mono hG) (fun _ => ⟨v, rfl⟩) hS

/-- What the descent proves of a run list `Y`, entered with carry 1 behind a wall or with carry
0 behind a carry-0 stretch. -/
abbrev DD (P : List Nat → List Gp → Prop) (Y : List Nat) : Prop :=
  ∀ S, DC P S →
    (∀ G, gd false G → Ep P (lp 1 Y (w :: (G ++ S)))) ∧
    (∀ A G, Inv0 A → gd false G → Ep P (lp 0 Y (A ++ w :: (G ++ S))))

include hn hh in
theorem dnil : DD P [] := by
  intro S hS
  refine ⟨fun G _ => trivial, fun A G hA hG => ?_⟩
  simp only [Ep, lp]
  obtain ⟨u, hu⟩ := inv0_end hA
  rw [e_rpw (hu (G ++ S))]
  exact ml hn hh (w :: G) false u S hG (fun h => by cases h) hS

include hn hh in
theorem d2 : DD P [2] := by
  intro S hS
  refine ⟨fun G hG => ?_, fun A G _ _ => ?_⟩
  · simp only [Ep, lp]
    exact ml hn hh (w :: G) false [] S hG (fun h => by cases h) hS
  · simp [Ep, lp]

/-- A word whose near side is items before an odd run of lone `2`s: the pass leaves it with
carry 1. -/
theorem desc' (its : List Bool) (Y : List Nat) (X : List Gp)
    (h : Ep P (lp 1 Y (w :: t :: iemit its X))) : E' P (enc (iflat its ++ [false]) ++ Y) X := by
  unfold E'
  rw [enc_append, List.append_assoc, lp_items]
  simpa [lp] using h

theorem gd_desc (its : List Bool) {G : List Gp} (h : gd false G) :
    gd false (t :: iemit its G) := gd_iemit its (gd_mono h)

include hn hh in
/-- The descent: every left turn whose runs past the turn point are even settles or leaves a
dot-ended word before the untouched tail. -/
theorem dl : ∀ (n : Nat) (Y : List Nat), Y.length ≤ n → EvenPos Y → DD P Y := by
  intro n
  induction n with
  | zero =>
    intro Y hY _
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hY)
    exact dnil hn hh
  | succ n ih =>
    intro Y hY hE
    have hbump : ∀ Y' : List Nat, Y'.length ≤ n → EvenPos Y' → DD P (bump Y') := by
      intro Y' hl he
      cases Y' with
      | nil => exact d2 hn hh
      | cons r Y'' => exact ih _ (by simpa [bump] using hl) (evenpos_bump he)
    cases Y with
    | nil => exact dnil hn hh
    | cons r Y' =>
      have hr := hE r (by simp)
      have hY' : EvenPos Y' := fun x hx => hE x (by simp [hx])
      have hl : Y'.length ≤ n := by simpa using hY
      intro S hS
      constructor
      · intro G hG
        simp only [Ep, lp, Nat.succ_eq_add_one, Nat.zero_add]
        by_cases h0 : (r - 1) % 3 = 0
        · rw [if_pos h0]
          obtain ⟨k, hk⟩ : ∃ k, (r - 1) / 3 = 2 * k + 1 := ⟨(r - 1) / 3 / 2, by omega⟩
          dsimp only
          rw [hk, e_rp (rp_rep_t _ _ _),
            show List.replicate (2 * k + 1) 2 = enc (iflat (List.replicate k false) ++ [false]) by
              simp [iflat_rep_false, enc_replicate, List.replicate_succ']]
          apply e_w hn hh
          apply desc'
          rw [iemit_append_tail]
          exact (hbump Y' hl hY' S hS).1 _ (gd_desc _ hG)
        rw [if_neg h0]
        by_cases h1 : (r - 1) % 3 = 1
        · rw [if_pos h1]
          exact (ih Y' hl hY' S hS).2 (o :: List.replicate ((r - 1) / 3) t) G
            (inv0_base _ (by omega)) hG
        · rw [if_neg h1]
          have := (ih Y' hl hY' S hS).1 (List.replicate ((r - 1) / 3 + 1) t ++ w :: G)
            ((gd_rep_t _ false _).2 hG)
          simpa only [List.append_assoc, List.cons_append] using this
      · intro A G hA hG
        simp only [Ep, lp, Nat.sub_zero]
        by_cases h0 : r % 3 = 0
        · rw [if_pos h0]
          obtain ⟨its, hits⟩ := inv0_turn hA (r / 3) (by omega) (by omega)
          dsimp only
          rw [e_rpw (hits _ _)]
          apply e_w hn hh
          apply desc'
          rw [iemit_append_tail]
          exact (hbump Y' hl hY' S hS).1 _ (gd_desc _ hG)
        rw [if_neg h0]
        by_cases h1 : r % 3 = 1
        · rw [if_pos h1]
          have := (ih Y' hl hY' S hS).2 (o :: (List.replicate (r / 3) t ++ A)) G
            (inv0_step _ A (by omega) hA) hG
          simpa only [List.append_assoc, List.cons_append] using this
        · rw [if_neg h1]
          have := (ih Y' hl hY' S hS).1 (List.replicate (r / 3 + 1) t ++ (A ++ w :: G))
            ((gd_rep_t _ false _).2 (hA.2 G hG))
          simpa only [List.append_assoc, List.cons_append] using this

theorem e_wfree {L : List Nat} {X : List Gp} (S : List Gp) (h : w ∉ X) :
    E P L (X ++ S) ↔ E P (rp L X).1 S := e_rp (rp_wfree_append L X S h)

include hn hh in
/-- The first pass of a bounce over general even runs, up to the first wall it writes. -/
theorem p1 (S : List Gp) (hS : DC P S)
    (hT : ∀ (Y : List Nat) (q : Nat) (as : List Nat), EvenPos Y → AllOdd as → q % 2 = 0 →
      2 ≤ q → E P (bump Y) (List.replicate q t ++ (chain as ++ S)))
    (hE : ∀ as : List Nat, AllOdd as → E P [2] (chain as ++ S)) (X : List Nat) (hX : EvenPos X) :
    ∀ as : List Nat, AllOdd as → Ep P (lp 0 X (chain as ++ S)) := by
  induction X with
  | nil => intro as has; exact hE as has
  | cons r X ih =>
    intro as has
    have hr := hX r (by simp)
    have hX' : EvenPos X := fun x hx => hX x (by simp [hx])
    simp only [Ep, lp, Nat.sub_zero]
    by_cases h0 : r % 3 = 0
    · rw [if_pos h0]
      exact hT X (r / 3) as hX' has (by omega) (by omega)
    rw [if_neg h0]
    by_cases h1 : r % 3 = 1
    · rw [if_pos h1]
      have := ih hX' (r / 3 :: as) (by
        intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · omega
        · exact has a ha)
      simpa only [chain, List.cons_append, List.append_assoc] using this
    · rw [if_neg h1]
      have := (dl hn hh _ X (Nat.le_refl _) hX' S hS).1
        (List.replicate (r / 3 + 1) t ++ chain as) ((gd_rep_t _ false _).2 (gd_chain as has))
      simpa only [List.append_assoc, List.cons_append] using this

include hn hh in
/-- A wall behind a word of even runs, given the claim past the wall. -/
theorem wallstep (X : List Nat) (S : List Gp) (hX : EvenPos X)
    (ih : ∀ L, EvenPos L → E P L S) : E P X (w :: S) := by
  apply e_w hn hh
  have hS : DC P S := fun v => ih _ (evenpos_enc _)
  refine p1 hn hh S hS ?_ ?_ X hX [] (fun a h => by cases h)
  · intro Y q as hY _ _ _
    rw [← List.append_assoc, e_wfree S (by simp [w_nmem_chain])]
    exact ih _ (evenpos_rp _ _ (evenpos_bump hY))
  · intro as _
    rw [e_wfree S (w_nmem_chain as)]
    exact ih _ (evenpos_rp _ _ (evenpos_two (fun r h => by cases h)))

include hn hh hc in
/-- The right frontier behind a word of even runs. -/
theorem front (X : List Nat) (hX : EvenPos X) : E P X [] := by
  apply e_nil hn hh
  have hS : DC P [o] := by
    intro v
    rw [e_o]
    have := wf hn hh hc (true :: v)
    simpa [bump] using this
  refine p1 hn hh [o] hS ?_ ?_ X hX [] (fun a h => by cases h)
  · intro Y q as hY has hq hq2
    obtain ⟨k, rfl⟩ : ∃ k, q = 2 * k + 1 + 1 := ⟨(q - 2) / 2, by omega⟩
    obtain ⟨its, hits⟩ := chain_parse_o as has (bump Y) (2 * k + 1)
    rw [e_rp (hits.trans (rfl : _ = rp _ [])),
      show iflat its ++ true :: List.replicate (2 * k + 1) false =
        iflat (its ++ true :: List.replicate k false) ++ [false] by
        simp [iflat_append, iflat, iflat_rep_false, List.replicate_succ']]
    apply e_nil hn hh
    apply desc'
    have e := iemit_append_tail (its ++ true :: List.replicate k false) [] [o]
    rw [List.nil_append] at e
    rw [e]
    exact (dl hn hh _ (bump Y) (Nat.le_refl _) (evenpos_bump hY) [o] hS).1
      (t :: iemit _ []) (gd_iemit _ rfl)
  · intro as has
    obtain ⟨its, hits⟩ := chain_parse_o as has [] 0
    have h' : rp [2] (chain as ++ [o]) = (enc (iflat its ++ [true]) ++ [], []) := hits
    rw [List.append_nil] at h'
    rw [e_rp (h'.trans (rfl : _ = rp _ []))]
    exact wf hn hh hc (iflat its)

include hn hh hc in
/-- Every left turn whose runs are even settles. -/
theorem glob : ∀ (R : List Gp) (L : List Nat), EvenPos L → E P L R
  | [], L, hL => front hn hh hc L hL
  | w :: R, L, hL => wallstep hn hh L R hL (fun L' hL' => glob R L' hL')
  | o :: R, L, hL => (e_o L R).2 (glob R (bump L) (evenpos_bump hL))
  | t :: R, L, hL => (e_t L R).2 (glob R (2 :: L) (evenpos_two hL))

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

/-! ## Odd runs

Odd runs come only from the start: a pass writes even runs. A left turn with odd runs is
compared with its proxy, the even list with the far side from the first odd run on replaced by a
single stand-in run; the two agree until a pass reaches the stand-in, and that pass consumes the
first odd run. -/

def oddc : List Nat → Nat
  | [] => 0
  | r :: L => (if r % 2 = 1 then 1 else 0) + oddc L

theorem oddc_bump (L : List Nat) : oddc (bump L) = oddc L := by
  cases L with
  | nil => rfl
  | cons r L => simp only [bump, oddc, show (r + 2) % 2 = r % 2 by omega]

theorem oddc_drop_le : ∀ (n : Nat) (L : List Nat), oddc (L.drop n) ≤ oddc L
  | 0, _ => Nat.le_refl _
  | _ + 1, [] => Nat.le_refl _
  | n + 1, _ :: L => by
    simp only [List.drop_succ_cons, oddc]
    have := oddc_drop_le n L
    omega

theorem pos_drop {L : List Nat} (h : Pos L) (n : Nat) : Pos (L.drop n) :=
  fun r hr => h r (List.mem_of_mem_drop hr)

theorem evenpos_drop {L : List Nat} (h : EvenPos L) (n : Nat) : EvenPos (L.drop n) :=
  fun r hr => h r (List.mem_of_mem_drop hr)

/-- A pass leaves the runs past its turn point, the nearest bumped. -/
theorem lp_suffix : ∀ (c : Nat) (L : List Nat) (acc : List Gp) (L' : List Nat) (R' : List Gp),
    lp c L acc = some (L', R') → ∃ j, L' = bump (L.drop (j + 1))
  | 0, [], _, L', R', h => by
    simp only [lp, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨0, by rw [← h.1]; rfl⟩
  | _ + 1, [], _, _, _, h => by simp [lp] at h
  | c, r :: L, acc, L', R', h => by
    simp only [lp] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨0, by rw [← h.1]; rfl⟩
    · split at h
      · obtain ⟨j, hj⟩ := lp_suffix 0 L _ L' R' h
        exact ⟨j + 1, by rw [hj]; rfl⟩
      · obtain ⟨j, hj⟩ := lp_suffix 1 L _ L' R' h
        exact ⟨j + 1, by rw [hj]; rfl⟩

theorem evenpos_next {L : List Nat} {R : List Gp} {L' : List Nat} {R' : List Gp}
    (hE : EvenPos L) (h : next L R = some (L', R')) : EvenPos L' := by
  obtain ⟨j, hj⟩ := lp_suffix 0 _ _ L' R' h
  rw [hj]
  exact evenpos_bump (evenpos_drop (evenpos_rp L R hE) _)

/-- A pass that reaches an odd run consumes it. -/
theorem real_reach (r : Nat) (O' : List Nat) (hp : Pos (r :: O')) (c : Nat)
    (acc : List Gp) :
    lp c (r :: O') acc = none ∨
      ∃ L'' R'', lp c (r :: O') acc = some (L'', R'') ∧ Pos L'' ∧ oddc L'' ≤ oddc O' := by
  rcases h : lp c (r :: O') acc with _ | ⟨L'', R''⟩
  · exact .inl rfl
  · refine .inr ⟨L'', R'', rfl, ?_, ?_⟩
    · obtain ⟨j, hj⟩ := lp_suffix c _ acc L'' R'' h
      rw [hj]
      exact pos_bump (pos_drop hp _)
    · obtain ⟨j, hj⟩ := lp_suffix c _ acc L'' R'' h
      rw [hj, oddc_bump]
      exact oddc_drop_le j O'

/-- The left pass over a prefix: `inl` if it turns there (what is left of the prefix, what it
wrote), `inr` if it runs past it (the carry, what it wrote). -/
def lpo : Nat → List Nat → List Gp → (List Nat × List Gp) ⊕ (Nat × List Gp)
  | c, [], acc => .inr (c, acc)
  | c, r :: L, acc =>
    if (r - c) % 3 = 0 then .inl (L, List.replicate ((r - c) / 3) t ++ acc)
    else if (r - c) % 3 = 1 then lpo 0 L (o :: (List.replicate ((r - c) / 3) t ++ acc))
    else lpo 1 L (w :: (List.replicate ((r - c) / 3 + 1) t ++ acc))

theorem lp_append (c : Nat) (A B : List Nat) (acc : List Gp) :
    lp c (A ++ B) acc = match lpo c A acc with
      | .inl (rest, acc') => some (bump (rest ++ B), acc')
      | .inr (c', acc') => lp c' B acc' := by
  induction A generalizing c acc with
  | nil => rfl
  | cons r A ih =>
    simp only [List.cons_append, lp, lpo]
    by_cases h0 : (r - c) % 3 = 0
    · rw [if_pos h0, if_pos h0]
    rw [if_neg h0, if_neg h0]
    by_cases h1 : (r - c) % 3 = 1
    · rw [if_pos h1, if_pos h1]; exact ih 0 _
    · rw [if_neg h1, if_neg h1]; exact ih 1 _

/-- `Lr` is the proxy `Lp` with its last run, the stand-in, replaced by `O`, whose head is odd. -/
def Rel (k : Nat) (Lp Lr : List Nat) : Prop :=
  ∃ D x O, Lp = D ++ [x] ∧ Lr = D ++ O ∧ (∃ r O', O = r :: O' ∧ r % 2 = 1) ∧ Pos O ∧
    oddc O ≤ k + 1

theorem rel_bump {k : Nat} {Lp Lr : List Nat} (h : Rel k Lp Lr) : Rel k (bump Lp) (bump Lr) := by
  obtain ⟨D, x, O, rfl, rfl, ⟨r, O', rfl, hodd⟩, hpos, hk⟩ := h
  cases D with
  | nil =>
    refine ⟨[], x + 2, (r + 2) :: O', rfl, rfl, ⟨r + 2, O', rfl, by omega⟩, pos_bump hpos, ?_⟩
    simp only [oddc] at hk ⊢
    rw [show (r + 2) % 2 = r % 2 by omega]
    exact hk
  | cons d D => exact ⟨(d + 2) :: D, x, r :: O', rfl, rfl, ⟨r, O', rfl, hodd⟩, hpos, hk⟩

theorem rel_two {k : Nat} {Lp Lr : List Nat} (h : Rel k Lp Lr) : Rel k (2 :: Lp) (2 :: Lr) := by
  obtain ⟨D, x, O, rfl, rfl, ho, hp, hk⟩ := h
  exact ⟨2 :: D, x, O, rfl, rfl, ho, hp, hk⟩

theorem rp_rel {k : Nat} : ∀ (R : List Gp) {Lp Lr : List Nat}, Rel k Lp Lr →
    (rp Lp R).2 = (rp Lr R).2 ∧ Rel k (rp Lp R).1 (rp Lr R).1
  | [], _, _, h => ⟨rfl, h⟩
  | w :: _, _, _, h => ⟨rfl, h⟩
  | o :: R, _, _, h => rp_rel R (rel_bump h)
  | t :: R, _, _, h => rp_rel R (rel_two h)

/-- One bounce of a left turn and its proxy: they agree, or the real pass reached the odd run. -/
theorem sim {k : Nat} {Lp Lr : List Nat} (hrel : Rel k Lp Lr) (R : List Gp) :
    (∃ Lp' Lr' R', next Lp R = some (Lp', R') ∧ next Lr R = some (Lr', R') ∧ Rel k Lp' Lr') ∨
    (next Lr R = none ∨ ∃ Lr' R', next Lr R = some (Lr', R') ∧ Pos Lr' ∧ oddc Lr' ≤ k) := by
  obtain ⟨h2, hrel1⟩ := rp_rel R hrel
  obtain ⟨D, x, O, hp, hr, ⟨r, O', rfl, hodd⟩, hpos, hk⟩ := hrel1
  simp only [next]
  rw [← h2, hp, hr, lp_append, lp_append]
  generalize acc0 (rp Lp R).2 = acc
  rcases lpo 0 D acc with ⟨rest, acc'⟩ | ⟨c', acc'⟩
  · exact .inl ⟨_, _, _, rfl, rfl, rel_bump ⟨rest, x, r :: O', rfl, rfl, ⟨r, O', rfl, hodd⟩, hpos, hk⟩⟩
  · refine .inr ?_
    have hk' : oddc O' ≤ k := by simp only [oddc, hodd, ↓reduceIte] at hk; omega
    rcases real_reach r O' hpos c' acc' with h | ⟨L'', R'', h, hp', ho⟩
    · exact .inl h
    · exact .inr ⟨L'', R'', h, hp', by omega⟩

theorem rp_cleanR : ∀ (k : Nat) (L : List Nat),
    rp L (cleanR k) = (List.replicate k 4 ++ bump L, [])
  | 0, _ => rfl
  | k + 1, L => by
    show rp (2 :: bump L) (cleanR k) = _
    rw [rp_cleanR k]
    simp [bump, List.replicate_succ']

theorem split_odd : ∀ L : List Nat, 0 < oddc L →
    ∃ D r O', L = D ++ r :: O' ∧ (∀ x ∈ D, x % 2 = 0) ∧ r % 2 = 1
  | [], h => by simp [oddc] at h
  | r :: L, h => by
    by_cases hr : r % 2 = 1
    · exact ⟨[], r, L, rfl, (fun x hx => by cases hx), hr⟩
    · have : 0 < oddc L := by simp only [oddc, hr, if_false] at h; omega
      obtain ⟨D, s, O', rfl, hD, hs⟩ := split_odd L this
      refine ⟨r :: D, s, O', rfl, fun x hx => ?_, hs⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · omega
      · exact hD x hx

theorem oddc_even_append : ∀ (D O : List Nat), (∀ x ∈ D, x % 2 = 0) → oddc (D ++ O) = oddc O
  | [], _, _ => rfl
  | d :: D, O, h => by
    have hd := h d (by simp)
    simp only [List.cons_append, oddc, show ¬ d % 2 = 1 by omega, if_false, Nat.zero_add]
    exact oddc_even_append D O (fun x hx => h x (by simp [hx]))

theorem even_of_oddc_zero : ∀ L : List Nat, oddc L = 0 → ∀ x ∈ L, x % 2 = 0
  | [], _, _, hx => by cases hx
  | r :: L, h, x, hx => by
    simp only [oddc] at h
    have hr : ¬ r % 2 = 1 := fun hr => by simp [hr] at h
    simp only [hr, if_false, Nat.zero_add] at h
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · exact even_of_oddc_zero L h x hx

/-- The claim at a proxy left turn: `P` at every real left turn it stands for. -/
def Qp (P : List Nat → List Gp → Prop) (k : Nat) (Lp : List Nat) (R : List Gp) : Prop :=
  EvenPos Lp → ∀ Lr, Rel k Lp Lr → P Lr R

/-! ## The theorem -/

/-- Every left turn with positive runs halts or reaches the clean bouncer: any predicate closed
backward under bounces that holds at halts and on the clean bouncer holds everywhere. -/
theorem settles {P : List Nat → List Gp → Prop}
    (hn : ∀ L R L' R', next L R = some (L', R') → P L' R' → P L R)
    (hh : ∀ L R, next L R = none → P L R)
    (hc : ∀ k, P [2] (cleanR k)) :
    ∀ (L : List Nat) (R : List Gp), Pos L → P L R := by
  suffices h : ∀ k L R, Pos L → oddc L ≤ k → P L R from fun L R hL => h _ L R hL (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro L R hL h0
    have hev := even_of_oddc_zero L (by omega)
    exact p_of_e (glob hn hh hc R L (fun r hr => ⟨by have := hL r hr; have := hev r hr; omega,
      hev r hr⟩))
  | succ k ih =>
    intro L R hL hk
    by_cases hk' : oddc L ≤ k
    · exact ih L R hL hk'
    obtain ⟨D, r, O', rfl, hD, hr⟩ := split_odd L (by omega)
    -- the real pass reaching the odd run
    have reach : ∀ Lr R, (next Lr R = none ∨
        ∃ Lr' R', next Lr R = some (Lr', R') ∧ Pos Lr' ∧ oddc Lr' ≤ k) → P Lr R := by
      intro Lr R h
      rcases h with h | ⟨Lr', R', h, hp, ho⟩
      · exact hh Lr R h
      · exact hn Lr R Lr' R' h (ih Lr' R' hp ho)
    have hnQ : ∀ Lp R Lp' R', next Lp R = some (Lp', R') → Qp P k Lp' R' → Qp P k Lp R := by
      intro Lp R Lp' R' hnext hQ hE Lr hrel
      rcases sim hrel R with ⟨Lp'', Lr', R'', h1, h2, hrel'⟩ | hcase
      · rw [hnext] at h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨h1a, h1b⟩ := h1
        subst h1a h1b
        exact hn _ _ _ _ h2 (hQ (evenpos_next hE hnext) _ hrel')
      · exact reach Lr R hcase
    have hhQ : ∀ Lp R, next Lp R = none → Qp P k Lp R := by
      intro Lp R hnone _ Lr hrel
      rcases sim hrel R with ⟨_, _, _, h1, _, _⟩ | hcase
      · rw [hnone] at h1; cases h1
      · exact reach Lr R hcase
    have hcQ : ∀ k', Qp P k [2] (cleanR k') := by
      intro k' _ Lr hrel
      obtain ⟨D', x, O, hp, rfl, ⟨s, O'', rfl, hs⟩, hpos, hko⟩ := hrel
      obtain rfl : D' = [] := by
        cases D' with
        | nil => rfl
        | cons d D' => simp at hp
      apply reach
      have hk'' : oddc O'' ≤ k := by simp only [oddc, hs, ↓reduceIte] at hko; omega
      simp only [next, rp_cleanR, acc0, List.nil_append]
      rw [show List.replicate k' 4 ++ bump (s :: O'') = List.replicate k' 4 ++ (s + 2) :: O'' from rfl,
        lp_dots]
      rcases real_reach (s + 2) O'' (pos_bump hpos) 0 (otp k' [o]) with
        h | ⟨L'', R'', h, hp', ho⟩
      · exact .inl h
      · exact .inr ⟨L'', R'', h, hp', by omega⟩
    have hE : EvenPos (D ++ [2]) := by
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact ⟨by have := hL x (by simp [hx]); have := hD x hx; omega, hD x hx⟩
      · exact ⟨by omega, by omega⟩
    have := p_of_e (glob hnQ hhQ hcQ R (D ++ [2]) hE)
    refine this hE _ ⟨D, 2, r :: O', rfl, rfl, ⟨r, O', rfl, hr⟩,
      fun x hx => hL x (by simp [hx]), ?_⟩
    rw [← oddc_even_append D (r :: O') hD]
    exact hk

end Decidability.M4N2.Blocks.T3Model
