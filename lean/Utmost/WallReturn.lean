import Utmost.HeavyReturn

/-!
# Excursions past a wall: from one lemma per excursion to `HeavyReturn`'s `hret`

`HeavyReturn.reaches_left_walk` settles a run given walkers off the heavy end and `hret`: until
the run settles or leaves its tape's left end, every time the head is right of a cell `P` it
comes back to `≤ P`. This file proves `hret` from a lemma about one excursion at a time.

**The picture.** Put `P` at the tape's right end, so that the cells right of `P` (the *region*)
start blank. They change only while the head is right of `P`. An *excursion* starts with a
move right from `P` onto `P + 1`, in a state that a move to the right enters, and ends at its
first return to `P`, the *wall*. If every excursion from a region word in a language `Lang`
settles or comes back with a region word in `Lang`, and the blank region is in `Lang`, then by
induction over time the region is in `Lang` at every return, every excursion comes back, and
`hret` holds.

**The lemma per excursion** (`WallR`) is stated on zippers, the way macro moves are proved: from
`q` on `h`, with the region word `h :: r`, the wall cell `a` and the cells `L` beyond it,

- the run stays right of the wall: before time `k` its left half is `X ++ a :: L` for some `X`;
- and at time `k` it has settled, or it is back on the wall, `⟨L, a, r'⟩`, with `Lang r'`.

The wall cell and everything beyond it are untouched, so they are arbitrary in the lemma: a
proof never needs to know what the heavy side holds. `Lang` is read up to trailing blanks
(`BlankStable`), as zippers carry blank cells at their ends or not.

**The bookkeeping** relates zippers to positions: while the head stays at or right of the tape's
left end, its cell is the left end plus the length of the zipper's left half (`track`), and the
same holds from an excursion's start while the left half is never empty (`track_ne`).
`exc` reads off one excursion, `inv` is the induction over time, and `hret_left` the result;
`reaches_left_wall` joins it to `reaches_left_walk`. The mirror image, for a frontier on the left
(`WallL`, `reaches_right_wall`), is proved the same way.

The theorems use `propext` and `Quot.sound` at most.
-/

namespace Utmost

namespace WallReturn

open PConf
open StepPotential

variable {m n : Nat} [NeZero n]

/-! ## Zippers and positions -/

/-- A language read up to trailing blanks. -/
def BlankStable (Lang : List (Fin n) → Prop) : Prop :=
  ∀ w w', SameCells w w' → Lang w → Lang w'

/-- The cells from the head rightwards, as a list. -/
theorem cell_add (t : Tape n) (p : Int) (i : Nat) :
    t.cell p (p + i) = (t.head :: t.right).getD i (blank n) := by
  cases i with
  | zero => rw [Int.ofNat_zero, Int.add_zero, Tape.cell_self]; rfl
  | succ i =>
    unfold Tape.cell
    rw [if_neg (by omega), if_neg (by omega), List.getD_cons_succ]
    congr 1
    omega

/-- The cells from the head leftwards, as a list. -/
theorem cell_sub (t : Tape n) (p : Int) (i : Nat) :
    t.cell p (p - i) = (t.head :: t.left).getD i (blank n) := by
  cases i with
  | zero => rw [Int.ofNat_zero, Int.sub_zero, Tape.cell_self]; rfl
  | succ i =>
    unfold Tape.cell
    rw [if_neg (by omega), if_pos (by omega), List.getD_cons_succ]
    congr 1
    omega

theorem halted_of_halt (M : TM m n) (k : Nat) {q : Fin m} {t : Tape n}
    (h : M.trans q t.head = .halt) : ∃ t', run M (k + 1) (.running q t) = .halted t' := by
  refine ⟨t, ?_⟩
  show run M k (step M (.running q t)) = _
  rw [show step M (.running q t) = .halted t by simp only [step, h]]
  exact run_halted M k t

theorem run_step (M : TM m n) (k : Nat) {q q₁ : Fin m} {t : Tape n} {w : Fin n} {d : Dir}
    (h : M.trans q t.head = .step w d q₁) :
    run M (k + 1) (.running q t) = run M k (.running q₁ (Tape.move d { t with head := w })) := by
  show run M k (step M (.running q t)) = _
  rw [show step M (.running q t) = .running q₁ (Tape.move d { t with head := w }) by
    simp only [step, h]]

theorem left_move_L (t : Tape n) (w : Fin n) :
    (Tape.move .L { t with head := w }).left = t.left.tail := by
  cases h : t.left <;> simp [Tape.move, Tape.moveLeft]

theorem left_move_R (t : Tape n) (w : Fin n) :
    (Tape.move .R { t with head := w }).left = w :: t.left := by
  cases h : t.right <;> simp [Tape.move, Tape.moveRight]

theorem right_move_R (t : Tape n) (w : Fin n) :
    (Tape.move .R { t with head := w }).right = t.right.tail := by
  cases h : t.right <;> simp [Tape.move, Tape.moveRight]

theorem right_move_L (t : Tape n) (w : Fin n) :
    (Tape.move .L { t with head := w }).right = w :: t.right := by
  cases h : t.left <;> simp [Tape.move, Tape.moveLeft]

theorem ofTape_eq {q q' : Fin m} {p p' : Int} {t t' : Tape n} (hq : q = q') (hp : p = p')
    (ht : t = t') : PConf.ofTape q p t = PConf.ofTape q' p' t' := by
  rw [hq, hp, ht]

/-- **Positions follow the zipper.** While the head stays at or right of the tape's left end
    `p - t.left.length`, its cell is that end plus the length of the zipper's left half. -/
theorem track (M : TM m n) : ∀ (k : Nat) (q : Fin m) (p : Int) (t : Tape n),
    (∀ i, i ≤ k → p - t.left.length ≤ (PConf.iter M i (PConf.ofTape q p t)).p) →
    (∀ i, i < k → ¬ PConf.halting M (PConf.iter M i (PConf.ofTape q p t))) →
    ∃ q' t', run M k (.running q t) = .running q' t' ∧
      PConf.iter M k (PConf.ofTape q p t) = PConf.ofTape q' (p - t.left.length + t'.left.length) t'
  | 0, q, p, t, _, _ => ⟨q, t, rfl, ofTape_eq rfl (by omega) rfl⟩
  | k + 1, q, p, t, hb, hh => by
    have h0 := hh 0 (Nat.succ_pos k)
    cases hM : M.trans q t.head with
    | halt => exact absurd ((PConf.ofTape_trans M q p t).trans hM) h0
    | step w d q₁ =>
      have hn := PConf.next_ofTape (p := p) hM
      have hlen : p + d.delta - ((Tape.move d { t with head := w }).left.length : Int) =
          p - t.left.length := by
        cases d with
        | L =>
          rw [left_move_L]
          cases hl : t.left with
          | nil =>
            have := hb 1 (by omega)
            rw [PConf.iter_succ', hn] at this
            change p - (t.left.length : Int) ≤ p + -1 at this
            rw [hl, List.length_nil] at this
            exact (by omega : False).elim
          | cons x l =>
            show p + -1 - ((l.length : Nat) : Int) = p - (((x :: l).length : Nat) : Int)
            rw [List.length_cons]
            omega
        | R =>
          rw [left_move_R, List.length_cons]
          show p + 1 - (((t.left.length + 1 : Nat)) : Int) = _
          omega
      obtain ⟨q', t', hr, hi⟩ := track M k q₁ (p + d.delta) (Tape.move d { t with head := w })
        (fun i hi => by
          rw [hlen]
          have := hb (i + 1) (by omega)
          rw [PConf.iter_succ', hn] at this
          exact this)
        (fun i hi => by
          have := hh (i + 1) (by omega)
          rw [PConf.iter_succ', hn] at this
          exact this)
      refine ⟨q', t', (run_step M k hM).trans hr, ?_⟩
      rw [PConf.iter_succ', hn, hi, hlen]

/-- **The same from an excursion's start:** while the zipper's left half is never empty before
    time `k`, the head's cell is its start plus the change in the left half's length. -/
theorem track_ne (M : TM m n) : ∀ (k : Nat) (q : Fin m) (p : Int) (t : Tape n),
    (∀ i, i < k → ∃ q' t', run M i (.running q t) = .running q' t' ∧ t'.left ≠ []) →
    ∀ q' t', run M k (.running q t) = .running q' t' →
      PConf.iter M k (PConf.ofTape q p t) = PConf.ofTape q' (p - t.left.length + t'.left.length) t'
  | 0, q, p, t, _, q', t', hr => by
    cases hr
    exact ofTape_eq rfl (by omega) rfl
  | k + 1, q, p, t, hne, q', t', hr => by
    obtain ⟨q0, t0, h0, hl0⟩ := hne 0 (Nat.succ_pos k)
    cases h0
    cases hM : M.trans q t.head with
    | halt =>
      obtain ⟨t'', ht⟩ := halted_of_halt M k hM
      rw [ht] at hr
      exact absurd hr (by simp)
    | step w d q₁ =>
      have hn := PConf.next_ofTape (p := p) hM
      have hlen : p + d.delta - ((Tape.move d { t with head := w }).left.length : Int) =
          p - t.left.length := by
        cases d with
        | L =>
          rw [left_move_L]
          cases hl : t.left with
          | nil => exact absurd hl hl0
          | cons x l =>
            show p + -1 - ((l.length : Nat) : Int) = p - (((x :: l).length : Nat) : Int)
            rw [List.length_cons]
            omega
        | R =>
          rw [left_move_R, List.length_cons]
          show p + 1 - (((t.left.length + 1 : Nat)) : Int) = _
          omega
      rw [run_step M k hM] at hr
      have hi := track_ne M k q₁ (p + d.delta) (Tape.move d { t with head := w })
        (fun i hi => by
          have := hne (i + 1) (by omega)
          rw [run_step M i hM] at this
          exact this) q' t' hr
      rw [PConf.iter_succ', hn, hi, hlen]

/-- A halting instruction before a time at which the run is not settled is impossible. -/
theorem not_halting_of {A : Mitm} {M : TM m n} {q : Fin m} {t : Tape n} {p : Int} {i : Nat}
    (h : Rank.settled A (run M (i + 1) (.running q t)) = false) :
    ¬ PConf.halting M (PConf.iter M i (PConf.ofTape q p t)) := fun hh => by
  rw [HeavyReturn.settled_of_halting A M hh] at h
  exact Bool.noConfusion h

/-! ## A frontier on the right -/

/-- **The lemma per excursion, frontier on the right.** From `q`, entered by a move to the right,
    on the first cell `h` of a region word `h :: r` in `Lang`, with the wall cell `a` and the cells
    `L` beyond it: the run stays right of the wall until time `k`, and at time `k` it has settled
    or stands on the wall with a region word in `Lang`. -/
def WallR (M : TM m n) (A : Mitm) (Lang : List (Fin n) → Prop) : Prop :=
  ∀ (q : Fin m) (a : Fin n) (L : List (Fin n)) (h : Fin n) (r : List (Fin n)),
    HeavyReturn.EnteredR M q → Lang (h :: r) →
    ∃ k, (∀ j, j < k → ∃ q' X h' r',
        run M j (.running q ⟨a :: L, h, r⟩) = .running q' ⟨X ++ a :: L, h', r'⟩) ∧
      (Rank.settled A (run M k (.running q ⟨a :: L, h, r⟩)) = true ∨
        ∃ q' r', run M k (.running q ⟨a :: L, h, r⟩) = .running q' ⟨L, a, r'⟩ ∧ Lang r')

/-- The region right of `P` is in `Lang`, read up to trailing blanks. -/
def InR (Lang : List (Fin n) → Prop) (f : Int → Fin n) (P : Int) : Prop :=
  ∃ w, Lang w ∧ ∀ i : Nat, w.getD i (blank n) = f (P + 1 + i)

section Right

variable {A : Mitm} {M : TM m n} {Lang : List (Fin n) → Prop} {q : Fin m} {t : Tape n}
  {p P : Int}

/-- **One excursion.** At `j0` the head is on the wall `P` with the region in `Lang`, and steps
    onto `P + 1`. Then for some `k` the head stays right of `P` from `j0 + 1` to `j0 + k`, and at
    `j0 + 1 + k` the run has settled or is back on `P` with the region in `Lang`. -/
theorem exc (hS : BlankStable Lang) (hW : WallR M A Lang) {j0 : Nat}
    (hb : ∀ j, j ≤ j0 + 1 → p - t.left.length ≤ (PConf.iter M j (PConf.ofTape q p t)).p)
    (hh : ∀ j, j ≤ j0 → ¬ PConf.halting M (PConf.iter M j (PConf.ofTape q p t)))
    (hP : (PConf.iter M j0 (PConf.ofTape q p t)).p = P) (hP1 : (PConf.iter M (j0 + 1) (PConf.ofTape q p t)).p = P + 1)
    (hL : InR Lang (PConf.iter M j0 (PConf.ofTape q p t)).f P) :
    ∃ k, (∀ j, j < k → P < (PConf.iter M (j0 + 1 + j) (PConf.ofTape q p t)).p) ∧
      (Rank.settled A (run M (j0 + 1 + k) (.running q t)) = true ∨
        ((PConf.iter M (j0 + 1 + k) (PConf.ofTape q p t)).p = P ∧
          InR Lang (PConf.iter M (j0 + 1 + k) (PConf.ofTape q p t)).f P)) := by
  obtain ⟨q₁, t₁, hr1, hi1⟩ := track M (j0 + 1) q p t hb (fun j hj => hh j (by omega))
  have hpos : p - (t.left.length : Int) + t₁.left.length = P + 1 := by
    rw [← hP1, hi1]; rfl
  have hbP := hb j0 (by omega)
  rw [hP] at hbP
  obtain ⟨l₁, h₁, r₁⟩ := t₁
  cases l₁ with
  | nil =>
    change p - (t.left.length : Int) + (0 : Nat) = P + 1 at hpos
    exact absurd hpos (by omega)
  | cons a L =>
  have hpos' : p - (t.left.length : Int) + ((a :: L).length : Nat) = P + 1 := hpos
  rw [hpos'] at hi1
  -- the state is entered by a move right
  have hstep : (PConf.next M (PConf.iter M j0 (PConf.ofTape q p t))).p = (PConf.iter M j0 (PConf.ofTape q p t)).p + 1 := by
    show (PConf.iter M (j0 + 1) (PConf.ofTape q p t)).p = _
    rw [hP1, hP]
  have htr := LowCell.trans_of_right (hh j0 (Nat.le_refl _)) hstep
  have hq1 : (PConf.next M (PConf.iter M j0 (PConf.ofTape q p t))).q = q₁ := by
    show (PConf.iter M (j0 + 1) (PConf.ofTape q p t)).q = q₁
    rw [hi1]; rfl
  rw [hq1] at htr
  have hent : HeavyReturn.EnteredR M q₁ := ⟨_, _, _, htr⟩
  -- the region word at the start
  obtain ⟨w, hw, hwf⟩ := hL
  have hreg : ∀ i : Nat, w.getD i (blank n) = (h₁ :: r₁).getD i (blank n) := by
    intro i
    rw [hwf i, ← PConf.next_f_of_ne M _ (x := P + 1 + i) (by rw [hP]; omega)]
    show (PConf.iter M (j0 + 1) (PConf.ofTape q p t)).f _ = _
    rw [hi1]
    show Tape.cell ⟨a :: L, h₁, r₁⟩ (P + 1) (P + 1 + i) = _
    exact cell_add _ _ i
  obtain ⟨k, hsh, hout⟩ := hW q₁ a L h₁ r₁ hent (hS w _ hreg hw)
  have erun : ∀ j, run M (j0 + 1 + j) (.running q t) = run M j (.running q₁ ⟨a :: L, h₁, r₁⟩) := by
    intro j; rw [run_add, hr1]
  have eiter : ∀ j, PConf.iter M (j0 + 1 + j) (PConf.ofTape q p t) =
      PConf.iter M j (PConf.ofTape q₁ (P + 1) ⟨a :: L, h₁, r₁⟩) := by
    intro j; rw [Nat.add_comm, PConf.iter_add, hi1]
  have hne : ∀ j, j < k → ∃ q' t', run M j (.running q₁ ⟨a :: L, h₁, r₁⟩) = .running q' t' ∧
      t'.left ≠ [] := by
    intro j hj
    obtain ⟨q', X, h', r', e⟩ := hsh j hj
    exact ⟨q', _, e, by cases X <;> simp⟩
  refine ⟨k, fun j hj => ?_, ?_⟩
  · obtain ⟨q', X, h', r', e⟩ := hsh j hj
    rw [eiter, track_ne M j q₁ (P + 1) _ (fun i hi => hne i (by omega)) q' _ e]
    show P < P + 1 - (((a :: L).length : Nat) : Int) + ((X ++ a :: L).length : Nat)
    rw [List.length_append]
    omega
  · rcases hout with hs | ⟨q', r', e, hl⟩
    · exact Or.inl (by rw [erun]; exact hs)
    · refine Or.inr ?_
      rw [eiter, track_ne M k q₁ (P + 1) _ hne q' _ e]
      have hp : P + 1 - (((a :: L).length : Nat) : Int) + (L.length : Nat) = P := by
        rw [List.length_cons]; omega
      rw [hp]
      refine ⟨rfl, r', hl, fun i => ?_⟩
      show _ = Tape.cell ⟨L, a, r'⟩ P (P + 1 + i)
      rw [show P + 1 + (i : Int) = P + ((i + 1 : Nat) : Int) by omega, cell_add]
      rfl

/-- **The region at every return.** Until the run settles or leaves its tape's left end, the
    region right of `P` is in `Lang` whenever the head is at `≤ P`. -/
theorem inv (h0 : Lang []) (hS : BlankStable Lang) (hW : WallR M A Lang)
    (hblank : ∀ x, P < x → t.cell p x = blank n) (hpP : p ≤ P) :
    ∀ j, (∀ j', j' ≤ j → Rank.settled A (run M j' (.running q t)) = false) →
      (∀ j', j' ≤ j → p - t.left.length ≤ (PConf.iter M j' (PConf.ofTape q p t)).p) →
      (PConf.iter M j (PConf.ofTape q p t)).p ≤ P → InR Lang (PConf.iter M j (PConf.ofTape q p t)).f P := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro hns hb hj
    cases j with
    | zero =>
      refine ⟨[], h0, fun i => ?_⟩
      rw [List.getD_nil]
      exact (hblank _ (by omega)).symm
    | succ j =>
      have hh : ∀ i, i ≤ j → ¬ PConf.halting M (PConf.iter M i (PConf.ofTape q p t)) :=
        fun i hi => not_halting_of (hns (i + 1) (by omega))
      by_cases hle : (PConf.iter M j (PConf.ofTape q p t)).p ≤ P
      · obtain ⟨w, hw, hwf⟩ := ih j (Nat.lt_succ_self j) (fun i hi => hns i (by omega))
          (fun i hi => hb i (by omega)) hle
        refine ⟨w, hw, fun i => ?_⟩
        rw [hwf i]
        exact (PConf.next_f_of_ne M _ (by omega)).symm
      · -- the excursion that the head is on at time `j`
        obtain ⟨j0, hj0, hP0, hlast⟩ := LowCell.exists_last (P := fun i =>
          (PConf.iter M i (PConf.ofTape q p t)).p ≤ P) (t := j) ⟨0, Nat.zero_le _, hpP⟩
        have hj0' : j0 < j := by
          rcases Nat.lt_or_ge j0 j with h | h
          · exact h
          · have e : j0 = j := by omega
            subst e; exact absurd hP0 hle
        have hmove := LowCell.iter_p_succ (hh j0 (by omega))
        have hgt := hlast (j0 + 1) (Nat.lt_succ_self _) (by omega)
        have hP : (PConf.iter M j0 (PConf.ofTape q p t)).p = P := by omega
        have hP1 : (PConf.iter M (j0 + 1) (PConf.ofTape q p t)).p = P + 1 := by omega
        have hL := ih j0 (by omega) (fun i hi => hns i (by omega)) (fun i hi => hb i (by omega))
          hP0
        obtain ⟨k, hgtk, hout⟩ := exc hS hW (fun i hi => hb i (by omega))
          (fun i hi => hh i (by omega)) hP hP1 hL
        rcases Nat.lt_or_ge (j0 + 1 + k) (j + 1) with hs | hs
        · rcases hout with hset | ⟨hp, _⟩
          · rw [hns _ (by omega)] at hset; exact Bool.noConfusion hset
          · exact (hlast (j0 + 1 + k) (by omega) (by omega) (Int.le_of_eq hp)).elim
        · rcases Nat.lt_or_ge (j + 1) (j0 + 1 + k) with hs' | hs'
          · have := hgtk (j - j0) (by omega)
            rw [show j0 + 1 + (j - j0) = j + 1 by omega] at this
            exact absurd hj (by omega)
          · have e : j0 + 1 + k = j + 1 := by omega
            rcases hout with hset | ⟨_, hin⟩
            · rw [e, hns _ (Nat.le_refl _)] at hset; exact Bool.noConfusion hset
            · rw [e] at hin; exact hin

/-- **`hret` from the lemma per excursion**, with `P` at or right of the head and the cells right
    of `P` blank. -/
theorem hret_left (h0 : Lang []) (hS : BlankStable Lang) (hW : WallR M A Lang)
    (hblank : ∀ x, P < x → t.cell p x = blank n) (hpP : p ≤ P) :
    ∀ i, (∀ j, j ≤ i → Rank.settled A (run M j (.running q t)) = false) →
      (∀ j, j ≤ i → p - t.left.length ≤ (PConf.iter M j (PConf.ofTape q p t)).p) →
      P < (PConf.iter M i (PConf.ofTape q p t)).p →
      ∃ k, i < k ∧ (Rank.settled A (run M k (.running q t)) = true ∨
        (PConf.iter M k (PConf.ofTape q p t)).p ≤ P) := by
  intro i hns hb hi
  have hh : ∀ j, j < i → ¬ PConf.halting M (PConf.iter M j (PConf.ofTape q p t)) :=
    fun j hj => not_halting_of (hns (j + 1) (by omega))
  obtain ⟨j0, hj0, hP0, hlast⟩ := LowCell.exists_last (P := fun j =>
    (PConf.iter M j (PConf.ofTape q p t)).p ≤ P) (t := i) ⟨0, Nat.zero_le _, hpP⟩
  have hj0' : j0 < i := by
    rcases Nat.lt_or_ge j0 i with h | h
    · exact h
    · have e : j0 = i := by omega
      subst e; exact absurd hP0 (by omega)
  have hmove := LowCell.iter_p_succ (hh j0 hj0')
  have hgt := hlast (j0 + 1) (Nat.lt_succ_self _) (by omega)
  have hP : (PConf.iter M j0 (PConf.ofTape q p t)).p = P := by omega
  have hP1 : (PConf.iter M (j0 + 1) (PConf.ofTape q p t)).p = P + 1 := by omega
  have hL := inv h0 hS hW hblank hpP j0 (fun j hj => hns j (by omega))
    (fun j hj => hb j (by omega)) hP0
  obtain ⟨k, _, hout⟩ := exc hS hW (fun j hj => hb j (by omega)) (fun j hj => hh j (by omega))
    hP hP1 hL
  rcases Nat.lt_or_ge i (j0 + 1 + k) with hs | hs
  · refine ⟨j0 + 1 + k, hs, ?_⟩
    rcases hout with hset | ⟨hp, _⟩
    · exact Or.inl hset
    · exact Or.inr (by rw [hp]; exact Int.le_refl P)
  · rcases hout with hset | ⟨hp, _⟩
    · rw [hns _ hs] at hset; exact Bool.noConfusion hset
    · exact (hlast (j0 + 1 + k) (by omega) hs (Int.le_of_eq hp)).elim

end Right

/-- **A frontier on the right, settled.** A left-heavy certificate, walkers off the left end, the
    lemma per excursion and the blank region in `Lang`: every configuration halts or enters the
    closed set. -/
theorem reaches_left_wall {A : Mitm} {C : Cert m n} {M : TM m n} (hC : Valid C M)
    (hwf : A.wellFormed n = true)
    (hwalk : ∀ (q' : Fin m) (r : List (Fin n)), Entered M q' →
      Rank.Reaches M (Rank.settled A) (.running q' ⟨[], blank n, r⟩))
    {Lang : List (Fin n) → Prop} (h0 : Lang []) (hS : BlankStable Lang) (hW : WallR M A Lang) :
    ∀ c : Config m n, Rank.Reaches M (Rank.settled A) c
  | .halted _ => ⟨0, rfl⟩
  | .running q t => HeavyReturn.reaches_left_walk hC hwf hwalk (p := 0)
      (P := ((t.right.length : Nat) : Int))
      (hret_left h0 hS hW (fun x hx => Tape.cell_right t 0 x (by omega)) (by omega))

/-! ## A frontier on the left -/

/-- **Positions follow the zipper, mirrored.** While the head stays at or left of the tape's
    right end `p + t.right.length`, its cell is that end minus the length of the zipper's right
    half. -/
theorem trackR (M : TM m n) : ∀ (k : Nat) (q : Fin m) (p : Int) (t : Tape n),
    (∀ i, i ≤ k → (PConf.iter M i (PConf.ofTape q p t)).p ≤ p + t.right.length) →
    (∀ i, i < k → ¬ PConf.halting M (PConf.iter M i (PConf.ofTape q p t))) →
    ∃ q' t', run M k (.running q t) = .running q' t' ∧
      PConf.iter M k (PConf.ofTape q p t) =
        PConf.ofTape q' (p + t.right.length - t'.right.length) t'
  | 0, q, p, t, _, _ => ⟨q, t, rfl, ofTape_eq rfl (by omega) rfl⟩
  | k + 1, q, p, t, hb, hh => by
    have h0 := hh 0 (Nat.succ_pos k)
    cases hM : M.trans q t.head with
    | halt => exact absurd ((PConf.ofTape_trans M q p t).trans hM) h0
    | step w d q₁ =>
      have hn := PConf.next_ofTape (p := p) hM
      have hlen : p + d.delta + ((Tape.move d { t with head := w }).right.length : Int) =
          p + t.right.length := by
        cases d with
        | R =>
          rw [right_move_R]
          cases hl : t.right with
          | nil =>
            have := hb 1 (by omega)
            rw [PConf.iter_succ', hn] at this
            change p + 1 ≤ p + (t.right.length : Int) at this
            rw [hl, List.length_nil] at this
            exact (by omega : False).elim
          | cons x l =>
            show p + 1 + ((l.length : Nat) : Int) = p + (((x :: l).length : Nat) : Int)
            rw [List.length_cons]
            omega
        | L =>
          rw [right_move_L, List.length_cons]
          show p + -1 + (((t.right.length + 1 : Nat)) : Int) = _
          omega
      obtain ⟨q', t', hr, hi⟩ := trackR M k q₁ (p + d.delta) (Tape.move d { t with head := w })
        (fun i hi => by
          rw [hlen]
          have := hb (i + 1) (by omega)
          rw [PConf.iter_succ', hn] at this
          exact this)
        (fun i hi => by
          have := hh (i + 1) (by omega)
          rw [PConf.iter_succ', hn] at this
          exact this)
      refine ⟨q', t', (run_step M k hM).trans hr, ?_⟩
      rw [PConf.iter_succ', hn, hi, hlen]

/-- **`track_ne`, mirrored:** while the zipper's right half is never empty before time `k`. -/
theorem track_neR (M : TM m n) : ∀ (k : Nat) (q : Fin m) (p : Int) (t : Tape n),
    (∀ i, i < k → ∃ q' t', run M i (.running q t) = .running q' t' ∧ t'.right ≠ []) →
    ∀ q' t', run M k (.running q t) = .running q' t' →
      PConf.iter M k (PConf.ofTape q p t) =
        PConf.ofTape q' (p + t.right.length - t'.right.length) t'
  | 0, q, p, t, _, q', t', hr => by
    cases hr
    exact ofTape_eq rfl (by omega) rfl
  | k + 1, q, p, t, hne, q', t', hr => by
    obtain ⟨q0, t0, h0, hl0⟩ := hne 0 (Nat.succ_pos k)
    cases h0
    cases hM : M.trans q t.head with
    | halt =>
      obtain ⟨t'', ht⟩ := halted_of_halt M k hM
      rw [ht] at hr
      exact absurd hr (by simp)
    | step w d q₁ =>
      have hn := PConf.next_ofTape (p := p) hM
      have hlen : p + d.delta + ((Tape.move d { t with head := w }).right.length : Int) =
          p + t.right.length := by
        cases d with
        | R =>
          rw [right_move_R]
          cases hl : t.right with
          | nil => exact absurd hl hl0
          | cons x l =>
            show p + 1 + ((l.length : Nat) : Int) = p + (((x :: l).length : Nat) : Int)
            rw [List.length_cons]
            omega
        | L =>
          rw [right_move_L, List.length_cons]
          show p + -1 + (((t.right.length + 1 : Nat)) : Int) = _
          omega
      rw [run_step M k hM] at hr
      have hi := track_neR M k q₁ (p + d.delta) (Tape.move d { t with head := w })
        (fun i hi => by
          have := hne (i + 1) (by omega)
          rw [run_step M i hM] at this
          exact this) q' t' hr
      rw [PConf.iter_succ', hn, hi, hlen]

/-- **The lemma per excursion, frontier on the left**, the mirror of `WallR`: from `q`, entered by
    a move to the left, on the first cell `h` of a region word `h :: l` (read leftwards) in `Lang`,
    with the wall cell `a` and the cells `R` beyond it on the right. -/
def WallL (M : TM m n) (A : Mitm) (Lang : List (Fin n) → Prop) : Prop :=
  ∀ (q : Fin m) (a : Fin n) (R : List (Fin n)) (h : Fin n) (l : List (Fin n)),
    Entered M q → Lang (h :: l) →
    ∃ k, (∀ j, j < k → ∃ q' X h' l',
        run M j (.running q ⟨l, h, a :: R⟩) = .running q' ⟨l', h', X ++ a :: R⟩) ∧
      (Rank.settled A (run M k (.running q ⟨l, h, a :: R⟩)) = true ∨
        ∃ q' l', run M k (.running q ⟨l, h, a :: R⟩) = .running q' ⟨l', a, R⟩ ∧ Lang l')

/-- The region left of `P`, read leftwards, is in `Lang` up to trailing blanks. -/
def InL (Lang : List (Fin n) → Prop) (f : Int → Fin n) (P : Int) : Prop :=
  ∃ w, Lang w ∧ ∀ i : Nat, w.getD i (blank n) = f (P - 1 - i)

section Left

variable {A : Mitm} {M : TM m n} {Lang : List (Fin n) → Prop} {q : Fin m} {t : Tape n}
  {p P : Int}

/-- **One excursion, mirrored.** -/
theorem excL (hS : BlankStable Lang) (hW : WallL M A Lang) {j0 : Nat}
    (hb : ∀ j, j ≤ j0 + 1 → (PConf.iter M j (PConf.ofTape q p t)).p ≤ p + t.right.length)
    (hh : ∀ j, j ≤ j0 → ¬ PConf.halting M (PConf.iter M j (PConf.ofTape q p t)))
    (hP : (PConf.iter M j0 (PConf.ofTape q p t)).p = P)
    (hP1 : (PConf.iter M (j0 + 1) (PConf.ofTape q p t)).p = P - 1)
    (hL : InL Lang (PConf.iter M j0 (PConf.ofTape q p t)).f P) :
    ∃ k, (∀ j, j < k → (PConf.iter M (j0 + 1 + j) (PConf.ofTape q p t)).p < P) ∧
      (Rank.settled A (run M (j0 + 1 + k) (.running q t)) = true ∨
        ((PConf.iter M (j0 + 1 + k) (PConf.ofTape q p t)).p = P ∧
          InL Lang (PConf.iter M (j0 + 1 + k) (PConf.ofTape q p t)).f P)) := by
  obtain ⟨q₁, t₁, hr1, hi1⟩ := trackR M (j0 + 1) q p t hb (fun j hj => hh j (by omega))
  have hpos : p + (t.right.length : Int) - t₁.right.length = P - 1 := by
    rw [← hP1, hi1]; rfl
  have hbP := hb j0 (by omega)
  rw [hP] at hbP
  obtain ⟨l₁, h₁, r₁⟩ := t₁
  cases r₁ with
  | nil =>
    change p + (t.right.length : Int) - (0 : Nat) = P - 1 at hpos
    exact absurd hpos (by omega)
  | cons a R =>
  have hpos' : p + (t.right.length : Int) - ((a :: R).length : Nat) = P - 1 := hpos
  rw [hpos'] at hi1
  have hstep : (PConf.next M (PConf.iter M j0 (PConf.ofTape q p t))).p =
      (PConf.iter M j0 (PConf.ofTape q p t)).p - 1 := by
    show (PConf.iter M (j0 + 1) (PConf.ofTape q p t)).p = _
    rw [hP1, hP]
  have htr := LowCell.trans_of_left (hh j0 (Nat.le_refl _)) hstep
  have hq1 : (PConf.next M (PConf.iter M j0 (PConf.ofTape q p t))).q = q₁ := by
    show (PConf.iter M (j0 + 1) (PConf.ofTape q p t)).q = q₁
    rw [hi1]; rfl
  rw [hq1] at htr
  have hent : Entered M q₁ := ⟨_, _, _, htr⟩
  obtain ⟨w, hw, hwf⟩ := hL
  have hreg : ∀ i : Nat, w.getD i (blank n) = (h₁ :: l₁).getD i (blank n) := by
    intro i
    rw [hwf i, ← PConf.next_f_of_ne M _ (x := P - 1 - i) (by rw [hP]; omega)]
    show (PConf.iter M (j0 + 1) (PConf.ofTape q p t)).f _ = _
    rw [hi1]
    show Tape.cell ⟨l₁, h₁, a :: R⟩ (P - 1) (P - 1 - i) = _
    exact cell_sub _ _ i
  obtain ⟨k, hsh, hout⟩ := hW q₁ a R h₁ l₁ hent (hS w _ hreg hw)
  have erun : ∀ j, run M (j0 + 1 + j) (.running q t) =
      run M j (.running q₁ ⟨l₁, h₁, a :: R⟩) := by
    intro j; rw [run_add, hr1]
  have eiter : ∀ j, PConf.iter M (j0 + 1 + j) (PConf.ofTape q p t) =
      PConf.iter M j (PConf.ofTape q₁ (P - 1) ⟨l₁, h₁, a :: R⟩) := by
    intro j; rw [Nat.add_comm, PConf.iter_add, hi1]
  have hne : ∀ j, j < k → ∃ q' t', run M j (.running q₁ ⟨l₁, h₁, a :: R⟩) = .running q' t' ∧
      t'.right ≠ [] := by
    intro j hj
    obtain ⟨q', X, h', l', e⟩ := hsh j hj
    exact ⟨q', _, e, by cases X <;> simp⟩
  refine ⟨k, fun j hj => ?_, ?_⟩
  · obtain ⟨q', X, h', l', e⟩ := hsh j hj
    rw [eiter, track_neR M j q₁ (P - 1) _ (fun i hi => hne i (by omega)) q' _ e]
    show P - 1 + (((a :: R).length : Nat) : Int) - ((X ++ a :: R).length : Nat) < P
    rw [List.length_append]
    omega
  · rcases hout with hs | ⟨q', l', e, hl⟩
    · exact Or.inl (by rw [erun]; exact hs)
    · refine Or.inr ?_
      rw [eiter, track_neR M k q₁ (P - 1) _ hne q' _ e]
      have hp : P - 1 + (((a :: R).length : Nat) : Int) - (R.length : Nat) = P := by
        rw [List.length_cons]; omega
      rw [hp]
      refine ⟨rfl, l', hl, fun i => ?_⟩
      show _ = Tape.cell ⟨l', a, R⟩ P (P - 1 - i)
      rw [show P - 1 - (i : Int) = P - ((i + 1 : Nat) : Int) by omega, cell_sub]
      rfl

/-- **The region at every return, mirrored.** -/
theorem invL (h0 : Lang []) (hS : BlankStable Lang) (hW : WallL M A Lang)
    (hblank : ∀ x, x < P → t.cell p x = blank n) (hpP : P ≤ p) :
    ∀ j, (∀ j', j' ≤ j → Rank.settled A (run M j' (.running q t)) = false) →
      (∀ j', j' ≤ j → (PConf.iter M j' (PConf.ofTape q p t)).p ≤ p + t.right.length) →
      P ≤ (PConf.iter M j (PConf.ofTape q p t)).p →
      InL Lang (PConf.iter M j (PConf.ofTape q p t)).f P := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro hns hb hj
    cases j with
    | zero =>
      refine ⟨[], h0, fun i => ?_⟩
      rw [List.getD_nil]
      exact (hblank _ (by omega)).symm
    | succ j =>
      have hh : ∀ i, i ≤ j → ¬ PConf.halting M (PConf.iter M i (PConf.ofTape q p t)) :=
        fun i hi => not_halting_of (hns (i + 1) (by omega))
      by_cases hle : P ≤ (PConf.iter M j (PConf.ofTape q p t)).p
      · obtain ⟨w, hw, hwf⟩ := ih j (Nat.lt_succ_self j) (fun i hi => hns i (by omega))
          (fun i hi => hb i (by omega)) hle
        refine ⟨w, hw, fun i => ?_⟩
        rw [hwf i]
        exact (PConf.next_f_of_ne M _ (by omega)).symm
      · obtain ⟨j0, hj0, hP0, hlast⟩ := LowCell.exists_last (P := fun i =>
          P ≤ (PConf.iter M i (PConf.ofTape q p t)).p) (t := j) ⟨0, Nat.zero_le _, hpP⟩
        have hj0' : j0 < j := by
          rcases Nat.lt_or_ge j0 j with h | h
          · exact h
          · have e : j0 = j := by omega
            subst e; exact absurd hP0 hle
        have hmove := LowCell.iter_p_succ (hh j0 (by omega))
        have hgt := hlast (j0 + 1) (Nat.lt_succ_self _) (by omega)
        have hP : (PConf.iter M j0 (PConf.ofTape q p t)).p = P := by omega
        have hP1 : (PConf.iter M (j0 + 1) (PConf.ofTape q p t)).p = P - 1 := by omega
        have hL := ih j0 (by omega) (fun i hi => hns i (by omega)) (fun i hi => hb i (by omega))
          hP0
        obtain ⟨k, hgtk, hout⟩ := excL hS hW (fun i hi => hb i (by omega))
          (fun i hi => hh i (by omega)) hP hP1 hL
        rcases Nat.lt_or_ge (j0 + 1 + k) (j + 1) with hs | hs
        · rcases hout with hset | ⟨hp, _⟩
          · rw [hns _ (by omega)] at hset; exact Bool.noConfusion hset
          · exact (hlast (j0 + 1 + k) (by omega) (by omega) (Int.le_of_eq hp.symm)).elim
        · rcases Nat.lt_or_ge (j + 1) (j0 + 1 + k) with hs' | hs'
          · have := hgtk (j - j0) (by omega)
            rw [show j0 + 1 + (j - j0) = j + 1 by omega] at this
            exact absurd hj (by omega)
          · have e : j0 + 1 + k = j + 1 := by omega
            rcases hout with hset | ⟨_, hin⟩
            · rw [e, hns _ (Nat.le_refl _)] at hset; exact Bool.noConfusion hset
            · rw [e] at hin; exact hin

/-- **`hret` of `reaches_right_walk` from the lemma per excursion.** -/
theorem hret_right (h0 : Lang []) (hS : BlankStable Lang) (hW : WallL M A Lang)
    (hblank : ∀ x, x < P → t.cell p x = blank n) (hpP : P ≤ p) :
    ∀ i, (∀ j, j ≤ i → Rank.settled A (run M j (.running q t)) = false) →
      (∀ j, j ≤ i → (PConf.iter M j (PConf.ofTape q p t)).p ≤ p + t.right.length) →
      (PConf.iter M i (PConf.ofTape q p t)).p < P →
      ∃ k, i < k ∧ (Rank.settled A (run M k (.running q t)) = true ∨
        P ≤ (PConf.iter M k (PConf.ofTape q p t)).p) := by
  intro i hns hb hi
  have hh : ∀ j, j < i → ¬ PConf.halting M (PConf.iter M j (PConf.ofTape q p t)) :=
    fun j hj => not_halting_of (hns (j + 1) (by omega))
  obtain ⟨j0, hj0, hP0, hlast⟩ := LowCell.exists_last (P := fun j =>
    P ≤ (PConf.iter M j (PConf.ofTape q p t)).p) (t := i) ⟨0, Nat.zero_le _, hpP⟩
  have hj0' : j0 < i := by
    rcases Nat.lt_or_ge j0 i with h | h
    · exact h
    · have e : j0 = i := by omega
      subst e; exact absurd hP0 (by omega)
  have hmove := LowCell.iter_p_succ (hh j0 hj0')
  have hgt := hlast (j0 + 1) (Nat.lt_succ_self _) (by omega)
  have hP : (PConf.iter M j0 (PConf.ofTape q p t)).p = P := by omega
  have hP1 : (PConf.iter M (j0 + 1) (PConf.ofTape q p t)).p = P - 1 := by omega
  have hL := invL h0 hS hW hblank hpP j0 (fun j hj => hns j (by omega))
    (fun j hj => hb j (by omega)) hP0
  obtain ⟨k, _, hout⟩ := excL hS hW (fun j hj => hb j (by omega)) (fun j hj => hh j (by omega))
    hP hP1 hL
  rcases Nat.lt_or_ge i (j0 + 1 + k) with hs | hs
  · refine ⟨j0 + 1 + k, hs, ?_⟩
    rcases hout with hset | ⟨hp, _⟩
    · exact Or.inl hset
    · exact Or.inr (by rw [hp]; exact Int.le_refl P)
  · rcases hout with hset | ⟨hp, _⟩
    · rw [hns _ hs] at hset; exact Bool.noConfusion hset
    · exact (hlast (j0 + 1 + k) (by omega) hs (Int.le_of_eq hp.symm)).elim

end Left

/-- **A frontier on the left, settled**: the mirror of `reaches_left_wall`, from a certificate
    for `M.reflect`, walkers off the right end and `WallL`. -/
theorem reaches_right_wall {A : Mitm} {C : Cert m n} {M : TM m n} (hC : Valid C M.reflect)
    (hwf : A.wellFormed n = true)
    (hwalk : ∀ (q' : Fin m) (l : List (Fin n)), HeavyReturn.EnteredR M q' →
      Rank.Reaches M (Rank.settled A) (.running q' ⟨l, blank n, []⟩))
    {Lang : List (Fin n) → Prop} (h0 : Lang []) (hS : BlankStable Lang) (hW : WallL M A Lang) :
    ∀ c : Config m n, Rank.Reaches M (Rank.settled A) c
  | .halted _ => ⟨0, rfl⟩
  | .running q t => HeavyReturn.reaches_right_walk hC hwf hwalk (p := 0)
      (P := -((t.left.length : Nat) : Int))
      (hret_right h0 hS hW (fun x hx => Tape.cell_left t 0 x (by omega)) (by omega))

end WallReturn

end Utmost
