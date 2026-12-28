import Utmost.Local

/-!
# `0LA1LB_1RC1LA_1RD0RC_1RA---` is decided

One of the eight "zigzag" machines that the `(4, 2)` docket left open
(`decidability/targets/4x2-docket.md`, "The zigzags"). `A`: 0 → 0LA,
1 → 1LB. `B`: 0 → 1RC, 1 → 1LA. `C`: 0 → 1RD, 1 → 0RC. `D`: 0 → 1RA,
1 halts.

**What it does.** `A` and `B` scan to the left without writing: `A` passes a
0, and `A` then `B` pass two ones. The scan turns where `B` meets a 0, that
is at the first 1 that `A` reads with a 0 on its left. The turn writes a 1 on
that 0; `C` erases the 1 and every 1 after it, and writes a 1 on the 0 that
ends them; `D` halts if the next cell holds a 1, and writes a 1 on it if it
holds a 0, and `A` starts the next scan from the cell after. So a turn is
the rewriting `0 1ⁿ 0 0 → 1 0ⁿ 1 1`, and it is a halt at `0 1ⁿ 0 1`.

**The closed set** is the scan that never turns: `A` on a cell, or `B` on a
1, with the ones from there to the left in pairs (`closed`). It does not
look at the cells right of the head.

**Why every run halts or enters it.** Call a stretch of cells *paired* if it
is made of 0s and pairs of ones (`Tok`). A scan of `A` moves the cells it
passes, unchanged and still paired, to the right of the head, so with a
paired right half-tape the scan from a cell turns at a place that depends on
the left half-tape alone, and what the turn finds on its right is `1ⁿ 0`
with `n` odd and then a paired stretch (`cscan`). After the turn the tape
reads `u 1 0ⁿ 1 1` up to the head, with `u` what lay left of the turn, and
the right half-tape is paired again. Then:

- on a 0 the next scan passes `1 1` and `0ⁿ`, and takes the 1 that the turn
  wrote as the first of a pair. So it is a scan of `B` from the last cell of
  `u` with a paired stretch after the 1: the same question with the left
  half-tape one cell shorter (`after_turn`, by the induction of `main`);
- on a 1 the scan turns at once, three cells back, and the turn erases the
  `1 1` it has just written and at least two more ones (`link`). This can
  repeat, once for each pair of ones the right half-tape has left, and each
  time it leaves `1 0ᵏ` with `k ≥ 3` behind it (`chain`). When it ends, on a
  0, the scan comes back to the last 1 left behind, and from there the
  machine halts within two turns (`stage1`, `haltB`) unless nothing was left
  behind but the first turn's own 1, when it is the case above.

So every configuration with `A` on a cell and a paired right half-tape halts
or enters the closed set, by induction on the left half-tape (`main`). From
a blank right half-tape every state gets to such a configuration or halts
(`settles_blank_right`), and cells right of the head that are not paired are
dealt with one at a time, by `Utmost.reaches_of_blank_right`: the closed set
does not look at them.

No rank was found for this machine: the search of `examples/docket.rs` stops
with 27 of 35 transitions unranked over the closed set above, and with more
over finer ones.

`decider` simulates until the machine halts or is in the closed set.
-/

namespace Decidability.M4N2.Docket.Zigzag1

open Utmost

-- utmost lean 0LA1LB_1RC1LA_1RD0RC_1RA--- --name machine
/-- Standard-format TM (4, 2): `0LA1LB_1RC1LA_1RD0RC_1RA---` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 3, 1 => .halt
  | _, _ => .halt

/-! ## States and symbols -/

abbrev sA : Fin 4 := 0
abbrev sB : Fin 4 := 1
abbrev sC : Fin 4 := 2
abbrev sD : Fin 4 := 3

/-- The blank. -/
abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1

theorem symbol_cases (x : Fin 2) : x = O ∨ x = I := by revert x; decide

theorem state_cases (q : Fin 4) : q = sA ∨ q = sB ∨ q = sC ∨ q = sD := by revert q; decide

/-! ## The closed set -/

/-- Whether the scan to the left never turns: from a cell where `A` is
    (`false`) or `B` is (`true`), over the cells listed, nearest first, with
    blanks beyond. -/
def pairs : Bool → List (Fin 2) → Bool
  | b, [] => !b
  | false, x :: l => pairs (x == I) l
  | true, x :: l => x == I && pairs false l

/-- The scan that never turns. -/
def closed (q : Fin 4) (t : Tape 2) : Bool :=
  (q == sA && pairs false (t.head :: t.left)) || (q == sB && pairs true (t.head :: t.left))

/-- A step from the closed set stays in it. -/
theorem closed_step (q : Fin 4) (t : Tape 2) (h : closed q t = true) :
    ∃ q' t', step machine (.running q t) = .running q' t' ∧ closed q' t' = true := by
  obtain ⟨l, a, r⟩ := t
  rcases state_cases q with rfl | rfl | rfl | rfl
  · rcases symbol_cases a with rfl | rfl
    · cases l with
      | nil => exact ⟨sA, ⟨[], O, O :: r⟩, rfl, rfl⟩
      | cons b l' => exact ⟨sA, ⟨l', b, O :: r⟩, rfl, h⟩
    · cases l with
      | nil => exact absurd h Bool.false_ne_true
      | cons b l' =>
        refine ⟨sB, ⟨l', b, I :: r⟩, rfl, ?_⟩
        have h' : ((b == I && pairs false l') || false) = true := h
        rw [Bool.or_false] at h'
        exact h'
  · rcases symbol_cases a with rfl | rfl
    · exact absurd h Bool.false_ne_true
    · cases l with
      | nil => exact ⟨sA, ⟨[], O, I :: r⟩, rfl, rfl⟩
      | cons b l' =>
        refine ⟨sA, ⟨l', b, I :: r⟩, rfl, ?_⟩
        show (pairs (b == I) l' || false) = true
        rw [Bool.or_false]
        exact h
  · exact absurd h Bool.false_ne_true
  · exact absurd h Bool.false_ne_true

/-- Nothing in the closed set halts. -/
theorem closed_not_halts (q : Fin 4) (t : Tape 2) (h : closed q t = true) :
    ¬ HaltsFrom machine q t :=
  not_halts_of_invariant machine (fun c => ∃ q t, c = .running q t ∧ closed q t = true)
    (by
      rintro _ ⟨q, t, rfl, h⟩
      obtain ⟨q', t', e, h'⟩ := closed_step q t h
      exact ⟨q', t', e, h'⟩)
    (by
      rintro _ ⟨q, t, rfl, _⟩
      rfl)
    _ ⟨q, t, rfl, h⟩

/-- The closed set does not look right of the head. -/
theorem closed_leftOnly : LeftOnly closed := fun _ _ _ _ _ => rfl

/-- The run from `c` halts or enters the closed set. -/
abbrev Settles (c : Config 4 2) : Prop := Rank.Reaches machine (stopAt closed) c

theorem settles_of_reaches {c c' : Config 4 2} (h : Reaches machine c c') (h' : Settles c') :
    Settles c :=
  Rank.reaches_of_reaches h h'

theorem settles_of_halts {c : Config 4 2} (h : Halts machine c) : Settles c :=
  reaches_stop_of_halts closed machine c h

/-! ## The seven steps -/

theorem A0L (L R : List (Fin 2)) :
    Reaches machine (.running sA (Tape.atL (O :: L) R)) (.running sA (Tape.atL L (O :: R))) :=
  Reaches.atL_left machine (q := sA) (a := O) (w := O) (q' := sA) rfl L R

theorem A1L (L R : List (Fin 2)) :
    Reaches machine (.running sA (Tape.atL (I :: L) R)) (.running sB (Tape.atL L (I :: R))) :=
  Reaches.atL_left machine (q := sA) (a := I) (w := I) (q' := sB) rfl L R

theorem B1L (L R : List (Fin 2)) :
    Reaches machine (.running sB (Tape.atL (I :: L) R)) (.running sA (Tape.atL L (I :: R))) :=
  Reaches.atL_left machine (q := sB) (a := I) (w := I) (q' := sA) rfl L R

theorem B0R (L R : List (Fin 2)) :
    Reaches machine (.running sB (Tape.atL (O :: L) R)) (.running sC (Tape.atR (I :: L) R)) :=
  Reaches.atL_right machine (q := sB) (a := O) (w := I) (q' := sC) rfl L R

theorem C0R (L R : List (Fin 2)) :
    Reaches machine (.running sC (Tape.atR L (O :: R))) (.running sD (Tape.atR (I :: L) R)) :=
  Reaches.atR_right machine (q := sC) (a := O) (w := I) (q' := sD) rfl L R

theorem C1R (L R : List (Fin 2)) :
    Reaches machine (.running sC (Tape.atR L (I :: R))) (.running sC (Tape.atR (O :: L) R)) :=
  Reaches.atR_right machine (q := sC) (a := I) (w := O) (q' := sC) rfl L R

theorem D0R (L R : List (Fin 2)) :
    Reaches machine (.running sD (Tape.atR L (O :: R))) (.running sA (Tape.atR (I :: L) R)) :=
  Reaches.atR_right machine (q := sD) (a := O) (w := I) (q' := sA) rfl L R

theorem D1H (L R : List (Fin 2)) : Halts machine (.running sD (Tape.atR L (I :: R))) :=
  ⟨1, step_atL_halt machine (q := sD) (a := I) rfl L R⟩

/-- `A` passes a stretch of blanks on its way left. -/
theorem sweepZeros : ∀ (k : Nat) (L R : List (Fin 2)),
    Reaches machine (.running sA (Tape.atL (List.replicate k O ++ L) R))
      (.running sA (Tape.atL L (List.replicate k O ++ R)))
  | 0, _, _ => Reaches.refl machine _
  | k + 1, L, R => by
    have s1 := A0L (List.replicate k O ++ L) R
    have s2 := sweepZeros k L (O :: R)
    rw [replicate_append_cons] at s2
    exact s1.trans s2

/-! ## Paired stretches -/

/-- A stretch of cells made of 0s and pairs of ones. -/
inductive Tok : List (Fin 2) → Prop
  | nil : Tok []
  | zero {z : List (Fin 2)} : Tok z → Tok (O :: z)
  | pair {z : List (Fin 2)} : Tok z → Tok (I :: I :: z)

theorem tok_zeros (k : Nat) {z : List (Fin 2)} (h : Tok z) : Tok (List.replicate k O ++ z) := by
  induction k with
  | zero => exact h
  | succ k ih => exact Tok.zero ih

/-- The second half of a turn: `C` on a paired stretch, with an even number
    of cells it has erased behind it. It erases the pairs of ones up to the
    first 0 and writes a 1 there; then `D` halts on a 1, or writes a 1 and
    leaves `A` on the rest of the stretch. -/
theorem cscan {z : List (Fin 2)} (h : Tok z) : ∀ (j : Nat) (Lc : List (Fin 2)),
    Halts machine (.running sC (Tape.atR (List.replicate (2 * j) O ++ Lc) z)) ∨
    ∃ (j' : Nat) (z' : List (Fin 2)), j ≤ j' ∧ Tok z' ∧ z'.length ≤ z.length ∧
      Reaches machine (.running sC (Tape.atR (List.replicate (2 * j) O ++ Lc) z))
        (.running sA (Tape.atR (I :: I :: (List.replicate (2 * j') O ++ Lc)) z')) := by
  induction h with
  | nil =>
    intro j Lc
    exact Or.inr ⟨j, [], Nat.le_refl _, Tok.nil, Nat.le_refl _,
      (C0R (List.replicate (2 * j) O ++ Lc) []).trans
        (D0R (I :: (List.replicate (2 * j) O ++ Lc)) [])⟩
  | @zero z0 hz _ =>
    intro j Lc
    have s1 := C0R (List.replicate (2 * j) O ++ Lc) z0
    cases hz with
    | nil =>
      exact Or.inr ⟨j, [], Nat.le_refl _, Tok.nil, Nat.zero_le _,
        s1.trans (D0R (I :: (List.replicate (2 * j) O ++ Lc)) [])⟩
    | @zero z1 hz' =>
      exact Or.inr ⟨j, z1, Nat.le_refl _, hz', Nat.le_add_right z1.length 2,
        s1.trans (D0R (I :: (List.replicate (2 * j) O ++ Lc)) z1)⟩
    | @pair z1 hz' => exact Or.inl (s1.halts_of (D1H _ _))
  | @pair z0 _ ih =>
    intro j Lc
    have s1 := (C1R (List.replicate (2 * j) O ++ Lc) (I :: z0)).trans
      (C1R (O :: (List.replicate (2 * j) O ++ Lc)) z0)
    rcases ih (j + 1) Lc with hh | ⟨j', z', hj, hz', hlen, hr⟩
    · exact Or.inl (s1.halts_of hh)
    · exact Or.inr ⟨j', z', Nat.le_of_succ_le hj, hz',
        Nat.le_trans hlen (Nat.le_add_right z0.length 2), s1.trans hr⟩

/-! ## A scan that comes back to a 1 with blanks on both sides -/

/-- `B` on a 0 with `1 0 1 1` on its right: the turn halts. -/
theorem haltB (L R : List (Fin 2)) :
    Halts machine (.running sB (Tape.atL (O :: L) (I :: O :: I :: I :: R))) :=
  ((B0R L _).trans ((C1R _ _).trans (C0R _ _))).halts_of (D1H _ _)

/-- `B` on a 0 with `1 0 0 0` on its right: after the turn the scan comes back
    at once, to `B` one cell further left with `1 0 1 1` on its right. -/
theorem stage1 (L R : List (Fin 2)) :
    Reaches machine (.running sB (Tape.atL (O :: L) (I :: O :: O :: O :: R)))
      (.running sB (Tape.atL L (I :: O :: I :: I :: O :: R))) :=
  (B0R L _).trans <| (C1R _ _).trans <| (C0R _ _).trans <| (D0R _ _).trans <|
    (A0L (I :: I :: O :: I :: L) R).trans <| (A1L _ _).trans <| (B1L _ _).trans <|
    (A0L _ _).trans (A1L _ _)

/-- What the chain needs of the cells left of the last 1 it left behind: a
    scan of `B` that comes back to them with `1 0 0 0` and a paired stretch on
    its right halts or enters the closed set. -/
def S (X : List (Fin 2)) : Prop :=
  ∀ R, Tok R → Settles (.running sB (Tape.atL X (I :: O :: O :: O :: R)))

/-- Two blanks there are enough: the machine halts within two turns. -/
theorem S0 (L : List (Fin 2)) : S (O :: O :: L) := fun R _ =>
  settles_of_halts ((stage1 (O :: L) R).halts_of (haltB L (O :: R)))

/-- And so is a blank half-tape. -/
theorem S_nil : S [] := fun R _ =>
  settles_of_halts ((stage1 [] R).halts_of (haltB [] (O :: R)))

/-! ## The chain -/

/-- A turn three cells back: `A` on `1 1` with `1 1` and a 0 behind it. The
    turn erases those four ones and the pairs after them, and leaves at least
    three blanks and the 1 it wrote behind the next `1 1`. -/
theorem link {z : List (Fin 2)} (hz : Tok z) (X : List (Fin 2)) :
    Halts machine (.running sA (Tape.atR (I :: I :: O :: X) (I :: I :: z))) ∨
    ∃ (k : Nat) (z' : List (Fin 2)), Tok z' ∧ z'.length ≤ z.length ∧
      Reaches machine (.running sA (Tape.atR (I :: I :: O :: X) (I :: I :: z)))
        (.running sA
          (Tape.atR (I :: I :: O :: O :: O :: (List.replicate k O ++ I :: X)) z')) := by
  have s1 : Reaches machine (.running sA (Tape.atR (I :: I :: O :: X) (I :: I :: z)))
      (.running sC (Tape.atR (List.replicate (2 * 2) O ++ I :: X) z)) :=
    (Reaches.atR_left machine (q := sA) (a := I) (w := I) (q' := sB) rfl
      (I :: I :: O :: X) (I :: z)).trans <|
    (B1L (I :: O :: X) _).trans <| (A1L (O :: X) _).trans <| (B0R X _).trans <|
    (C1R (I :: X) _).trans <| (C1R _ _).trans <| (C1R _ _).trans (C1R _ z)
  rcases cscan hz 2 (I :: X) with hh | ⟨j', z', hj, hz', hlen, hr⟩
  · exact Or.inl (s1.halts_of hh)
  · obtain ⟨j, rfl⟩ : ∃ j, j' = j + 2 := ⟨j' - 2, by omega⟩
    exact Or.inr ⟨2 * j + 1, z', hz', hlen, s1.trans hr⟩

/-- The scan after a turn that found a 0: back over `1 1` and the blanks to
    the 1 the turn before left, which it takes as the first of a pair. -/
theorem back (k : Nat) (X z : List (Fin 2)) :
    Reaches machine
      (.running sA (Tape.atL (O :: I :: I :: O :: O :: O :: (List.replicate k O ++ I :: X)) z))
      (.running sB
        (Tape.atL X (I :: O :: O :: O :: (List.replicate k O ++ I :: I :: O :: z)))) :=
  (A0L _ z).trans <| (A1L _ _).trans <| (B1L _ _).trans <|
    (sweepZeros (k + 3) (I :: X) (I :: I :: O :: z)).trans (A1L X _)

/-- A chain of turns three cells back halts or enters the closed set, by
    induction on the paired stretch it eats. -/
theorem chain : ∀ (n : Nat) (z : List (Fin 2)), z.length < n → Tok z → ∀ X, S X →
    Settles (.running sA (Tape.atR (I :: I :: O :: X) (I :: I :: z)))
  | 0, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, z, hn, hz, X, hX => by
    rcases link hz X with hh | ⟨k, z', hz', hlen, hr⟩
    · exact settles_of_halts hh
    · refine settles_of_reaches hr ?_
      cases hz' with
      | nil =>
        exact settles_of_reaches (back k X []) (hX _ (tok_zeros k (Tok.pair (Tok.zero Tok.nil))))
      | @zero z1 h0 =>
        exact settles_of_reaches (back k X z1) (hX _ (tok_zeros k (Tok.pair (Tok.zero h0))))
      | @pair z2 h2 =>
        have hl : z2.length + 2 ≤ z.length := hlen
        exact chain n z2 (by omega) h2 _ (S0 _)

/-! ## The induction on the left half-tape -/

/-- A turn at a 0 with `u` on its left, given what is known of `u`: the scan
    of `A` from its last cell, and two scans of `B`. -/
theorem after_turn (u : List (Fin 2))
    (hA : ∀ z, Tok z → Settles (.running sA (Tape.atL u z)))
    (hB1 : ∀ R, Tok R → Settles (.running sB (Tape.atL u (I :: O :: I :: I :: R))))
    (hB3 : S u) :
    ∀ z, Tok z → Settles (.running sB (Tape.atL (O :: u) (I :: z))) := by
  intro z hz
  have s1 : Reaches machine (.running sB (Tape.atL (O :: u) (I :: z)))
      (.running sC (Tape.atR (List.replicate (2 * 0) O ++ O :: I :: u) z)) :=
    (B0R u _).trans (C1R (I :: u) z)
  rcases cscan hz 0 (O :: I :: u) with hh | ⟨j', z', -, hz', -, hr⟩
  · exact settles_of_halts (s1.halts_of hh)
  · refine settles_of_reaches (s1.trans hr) ?_
    cases j' with
    | zero =>
      -- the turn erased one 1: `u 1 0 1 1` up to the head
      have b : ∀ R, Reaches machine (.running sA (Tape.atL (O :: I :: I :: O :: I :: u) R))
          (.running sB (Tape.atL u (I :: O :: I :: I :: O :: R))) := fun R =>
        (A0L _ R).trans <| (A1L _ _).trans <| (B1L _ _).trans <| (A0L _ _).trans (A1L u _)
      cases hz' with
      | nil => exact settles_of_reaches (b []) (hB1 _ (Tok.zero Tok.nil))
      | @zero z1 h0 => exact settles_of_reaches (b z1) (hB1 _ (Tok.zero h0))
      | @pair z2 h2 =>
        refine chain _ z2 (Nat.lt_succ_self _) h2 (I :: u) ?_
        intro R hR
        exact settles_of_reaches (B1L u _)
          (hA _ (Tok.pair (Tok.zero (Tok.zero (Tok.zero hR)))))
    | succ j =>
      -- it erased three or more: `u 1 0 0 0 … 1 1` up to the head
      have e : List.replicate (2 * (j + 1)) O ++ O :: I :: u =
          O :: O :: O :: (List.replicate (2 * j) O ++ I :: u) := by
        show O :: O :: (List.replicate (2 * j) O ++ O :: I :: u) = _
        rw [replicate_append_cons]
      rw [e]
      cases hz' with
      | nil =>
        exact settles_of_reaches (back (2 * j) u [])
          (hB3 _ (tok_zeros _ (Tok.pair (Tok.zero Tok.nil))))
      | @zero z1 h0 =>
        exact settles_of_reaches (back (2 * j) u z1)
          (hB3 _ (tok_zeros _ (Tok.pair (Tok.zero h0))))
      | @pair z2 h2 => exact chain _ z2 (Nat.lt_succ_self _) h2 _ (S0 _)

/-- `A` on a cell with a paired right half-tape, and `B` on a cell with a 1
    and then a paired stretch on its right, halt or enter the closed set: by
    induction on the left half-tape. -/
theorem main : ∀ (n : Nat) (u : List (Fin 2)), u.length ≤ n →
    (∀ z, Tok z → Settles (.running sA (Tape.atL u z))) ∧
    (∀ z, Tok z → Settles (.running sB (Tape.atL u (I :: z))))
  | _, [], _ => by
    have hA : ∀ z, Tok z → Settles (.running sA (Tape.atL [] z)) := fun z _ => ⟨0, rfl⟩
    exact ⟨hA, after_turn [] hA (fun R _ => settles_of_halts (haltB [] R)) S_nil⟩
  | 0, _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, x :: u, h => by
    have ih := main n u (Nat.le_of_succ_le_succ h)
    rcases symbol_cases x with rfl | rfl
    · exact ⟨fun z hz => settles_of_reaches (A0L u z) (ih.1 _ (Tok.zero hz)),
        after_turn u ih.1 (fun R hR => ih.2 _ (Tok.zero (Tok.pair hR)))
          (fun R hR => ih.2 _ (Tok.zero (Tok.zero (Tok.zero hR))))⟩
    · exact ⟨fun z hz => settles_of_reaches (A1L u z) (ih.2 z hz),
        fun z hz => settles_of_reaches (B1L u (I :: z)) (ih.1 _ (Tok.pair hz))⟩

/-! ## Every configuration -/

theorem settlesA (l : List (Fin 2)) (a : Fin 2) (r : List (Fin 2)) (hr : Tok r) :
    Settles (.running sA ⟨l, a, r⟩) :=
  (main _ (a :: l) (Nat.le_refl _)).1 r hr

theorem settlesC (l : List (Fin 2)) (a : Fin 2) : Settles (.running sC ⟨l, a, []⟩) := by
  rcases symbol_cases a with rfl | rfl
  · exact settles_of_reaches ((C0R l []).trans (D0R (I :: l) []))
      (settlesA (I :: I :: l) O [] Tok.nil)
  · exact settles_of_reaches ((C1R l []).trans ((C0R (O :: l) []).trans (D0R (I :: O :: l) [])))
      (settlesA (I :: I :: O :: l) O [] Tok.nil)

theorem settlesD (l : List (Fin 2)) (a : Fin 2) : Settles (.running sD ⟨l, a, []⟩) := by
  rcases symbol_cases a with rfl | rfl
  · exact settles_of_reaches (D0R l []) (settlesA (I :: l) O [] Tok.nil)
  · exact settles_of_halts (D1H l [])

/-- The states that a move to the right enters. -/
theorem enterR : ∀ (q : Fin 4) (a w : Fin 2) (q' : Fin 4),
    machine.trans q a = .step w .R q' → q' = sA ∨ q' = sC ∨ q' = sD := by
  decide

/-- `B` on a 1 with blanks on its right leaves that 1 behind, alone. The scan
    of `A` that follows is the scan on a blank right half-tape until the head
    comes back to the 1. -/
theorem settlesB (l : List (Fin 2)) (a : Fin 2) : Settles (.running sB ⟨l, a, []⟩) := by
  rcases symbol_cases a with rfl | rfl
  · exact settles_of_reaches (B0R l []) (settlesC (I :: l) O)
  · refine settles_of_reaches (B1L l []) ?_
    obtain ⟨k, hk⟩ := (main _ l (Nat.le_refl _)).1 [] Tok.nil
    refine reaches_append closed_leftOnly I [] ?_ k sA l.tail (l.headD (blank 2)) [] hk
    intro q a w q' hT l'
    rcases enterR q a w q' hT with rfl | rfl | rfl
    · exact settlesA l' I [] Tok.nil
    · exact settlesC l' I
    · exact settlesD l' I

/-- From a blank right half-tape every configuration halts or enters the
    closed set. -/
theorem settles_blank_right (q : Fin 4) (l : List (Fin 2)) (a : Fin 2) :
    Settles (.running q ⟨l, a, []⟩) := by
  rcases state_cases q with rfl | rfl | rfl | rfl
  · exact settlesA l a [] Tok.nil
  · exact settlesB l a
  · exact settlesC l a
  · exact settlesD l a

/-- Every configuration halts or enters the closed set. -/
theorem settles : ∀ c : Config 4 2, Settles c
  | .halted _ => ⟨0, rfl⟩
  | .running q ⟨l, a, r⟩ => reaches_of_blank_right closed_leftOnly settles_blank_right r q l a

/-- The decider: simulate until the machine halts or is in the closed set. -/
def decider : Fin 4 → Tape 2 → Bool := decideByStop machine closed settles

/-- Halting of `0LA1LB_1RC1LA_1RD0RC_1RA---` is decided from every state and
    every tape. -/
theorem decided : MachineDecidedBy machine decider :=
  machineDecidedBy_of_stop closed_not_halts settles

end Decidability.M4N2.Docket.Zigzag1
