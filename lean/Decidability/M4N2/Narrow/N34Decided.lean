import Decidability.M4N2.Narrow.N34Scan
import Decidability.M4N2.Narrow.N28

/-!
# Deciding #34 and its twin #28

The rank for #34 leaves visits to B on a blank left end with right
word `110Y`. The scan on `0Y` determines the next visit. Each leading
`1111110` in Y survives unchanged and can be set aside. On the remaining
word we count adjacent zeros first, then twice the length with a credit
for a short initial run of ones.
-/

namespace Decidability.M4N2.Narrow.N34

open Utmost

def visit (y : Word) : Config 4 2 := .running 1 ⟨[], O, I :: I :: O :: y⟩

abbrev six (w : Word) : Word := three (three w)

def pad : Nat → Word → Word
  | 0, w => w
  | n+1, w => pad n (six (O :: w))

def Good (w : Word) : Prop := ∀ n, Settles (visit (pad n w))

theorem Good.pad_one {w} (h : Good w) : Good (six (O :: w)) := fun n => h (n + 1)

def Safe : Out → Prop
  | .b v => Good (three v)
  | _ => True

/-- Only one phase returns to the left end. -/
theorem one_visit {y a} (h : Scan (O :: y) a) (ha : Safe a) : Settles (visit y) := by
  have r : Reaches machine (visit y) (start [] (I :: I :: O :: y)) := ⟨3, rfl⟩
  have ret := (h.pair.sound []).pre r
  cases a with
  | done => exact ret
  | b v =>
    have step : Reaches machine (backD [] v) (visit (three v)) := ⟨2, rfl⟩
    exact Rank.reaches_of_reaches (Reaches.trans ret step) (ha 0)
  | d v =>
    have stop : Halts machine (backB [] (block v)) := ⟨4, rfl⟩
    exact Rank.reaches_of_reaches ret (Rank.reaches_settled_of_halts machineClosed machine _ stop)

/-- Inserting six 1s and a separator just prepends `1110111` to the returned word. -/
def lift : Out → Out
  | .done => .done
  | .b v => .b (three (block v))
  | .d v => .d (three (block v))

theorem Scan.inert {y a} (h : Scan (O :: y) a) : Scan (O :: six (O :: y)) (lift a) := by
  cases a with
  | done => exact .zeroDone h.pair.pair.pair
  | b _ => exact .zeroD h.pair.pair.pair
  | d v => exact .zeroB h.pair.pair.pair (.turn (three (block v)))

theorem good_of_scan {y a} (h : Scan (O :: y) a) (ha : Safe a) : Good y := by
  intro n
  induction n generalizing y a with
  | zero => exact one_visit h ha
  | succ n ih =>
    apply ih h.inert
    cases a with
    | done | d _ => trivial
    | b _ => exact Good.pad_one ha

/-! ## Descent between visits -/

def credit (y : Word) : Nat :=
  if y.take 2 = [I,O] then 14
  else if y.take 3 = [I,I,O] then 9
  else if y.take 4 = [I,I,I,O] then 5
  else 0

def cost (y : Word) := 2 * y.length + credit y

theorem credit_one (w : Word) : credit (I :: O :: w) = 14 := rfl
theorem credit_two (w : Word) : credit (I :: I :: O :: w) = 9 := rfl
theorem credit_three (w : Word) : credit (three (O :: w)) = 5 := rfl
theorem credit_six (w : Word) : credit (six w) = 0 := rfl

theorem credit_le (v : Word) : credit (three v) ≤ 5 := by
  change (if (three v).take 4 = [I,I,I,O] then 5 else 0) ≤ 5
  split <;> decide

/-- The order on the word after the prefix that the visit leaves alone. -/
def Smaller (x y : Word) : Prop :=
  zz (O :: x) < zz (O :: y) ∨ zz (O :: x) = zz (O :: y) ∧ cost x < cost y

theorem Scan.zero_b {y v} (h : Scan (O :: y) (.b v)) :
    (∃ u, Scan y (.d u) ∧ v = three u) ∨
    (∃ u t, Scan y (.b u) ∧ Scan (I :: u) (.d t) ∧ v = block t) := by
  generalize e : Out.b v = a at h
  cases h with
  | zeroDone => cases e
  | zeroD g => cases e; exact .inl ⟨_, g, rfl⟩
  | @zeroB w u a g s =>
    cases a <;> cases e
    exact .inr ⟨_, _, g, s, rfl⟩

theorem Scan.d_start {w t} (h : Scan (I :: w) (.d t)) : ∃ r, w = I :: r := by
  generalize e : Out.d t = a at h
  cases h with
  | last | turn => cases e
  | pair => exact ⟨_, rfl⟩

/-- With two zeros the extra token always consumes at least one pair. -/
theorem smaller_zero {y v} (h : Scan (O :: O :: y) (.b v)) :
    Smaller (three v) (O :: y) := by
  left
  simp only [three, zz_zero_zero, zz_zero_one, zz_one]
  rcases h.zero_b with ⟨u, g, rfl⟩ | ⟨u, t, g, s, rfl⟩
  · have := g.d_bound.1
    simp only [three, zz_one]
    omega
  · have := g.b_bound.1
    have := s.d_bound.1
    simp only [block, three, zz_zero_one, zz_one] at *
    omega

/-- With an initial run of one, the returning nested scan leaves a run of three. -/
theorem smaller_one {w u t} (g : Scan (I :: w) (.b u)) (s : Scan (I :: u) (.d t)) :
    Smaller (three (block t)) (I :: w) := by
  obtain ⟨r, rfl⟩ := s.d_start
  have e := g.b_one rfl
  subst w
  have sb := s.d_bound
  unfold Smaller cost
  rw [credit_three, credit_one]
  simp only [Bound, block, three, zz_one, zz_zero_one, List.length_cons] at *
  apply lex_step <;> intros <;> omega

theorem smaller_two {w u} (g : Scan (I :: I :: O :: w) (.d u)) :
    Smaller (six u) (I :: I :: O :: w) := by
  have sb := g.d_bound
  unfold Smaller cost
  rw [credit_six, credit_two]
  simp only [Bound, six, three, zz_one, zz_zero_one, List.length_cons] at *
  apply lex_step <;> intros <;> omega

theorem smaller_three (w : Word) : Smaller (six w) (three (O :: w)) := by
  unfold Smaller cost
  rw [credit_six, credit_three]
  have := zz_le w
  simp only [six, three, zz_one, zz_zero_one, List.length_cons]
  apply lex_step <;> intros <;> omega

/-- Two pairs put a `0111` in front of the output. Setting aside one
    more surviving block saves at least three cells, worth six units. -/
theorem smaller_four {w t} (g : Scan (I :: three w) (.d (block t))) :
    Smaller (three t) (I :: three w) := by
  have sb := g.d_bound
  have := credit_le t
  unfold Smaller cost
  simp only [Bound, block, three, zz_one, zz_zero_one, List.length_cons] at *
  apply lex_step <;> intros <;> omega

theorem good_six {y u} (g : Scan (I :: y) (.d u))
    (ih : ∀ x, Smaller x (I :: y) → Good x) : Good (six u) := by
  obtain ⟨w, rfl⟩ := g.d_start
  cases w with
  | nil => cases g.unique (.pair .nil)
  | cons a w =>
    rcases bit a with rfl | rfl
    · exact ih _ (smaller_two g)
    cases w with
    | nil =>
      cases g.unique (.pair .last)
      exact good_of_scan (.zeroDone (.pair (.pair (.pair .nil)))) trivial
    | cons a w =>
      rcases bit a with rfl | rfl
      · cases g.unique (.pair (.turn w))
        exact ih _ (smaller_three _)
      · obtain ⟨a, h, _⟩ := scan_total w
        have e := g.unique h.pair.pair
        cases a <;> cases e
        exact (ih _ (smaller_four g)).pad_one

theorem visit_step (y : Word) (ih : ∀ x, Smaller x y → Good x) : Good y := by
  obtain ⟨a, h, _⟩ := scan_total (O :: y)
  apply good_of_scan h
  cases a with
  | done | d _ => trivial
  | b v =>
    change Good (three v)
    cases y with
    | nil => cases h.unique (.zeroDone .nil)
    | cons a w =>
      rcases bit a with rfl | rfl
      · exact ih _ (smaller_zero h)
      rcases h.zero_b with ⟨u, g, rfl⟩ | ⟨u, t, g, s, rfl⟩
      · exact good_six g ih
      · exact ih _ (smaller_one g s)

theorem good_all (y : Word) : Good y := by
  suffices ∀ n k, ∀ w : Word, zz (O :: w) = n → cost w = k → Good w from this _ _ y rfl rfl
  intro n
  induction n using Nat.strongRecOn with
  | _ n outer =>
    intro k
    induction k using Nat.strongRecOn with
    | _ k inner =>
      intro w hn hk
      apply visit_step
      rintro x (lt | ⟨e, lt⟩)
      · exact outer _ (hn ▸ lt) _ x rfl rfl
      · exact inner _ (hk ▸ lt) x (e.trans hn) rfl

/-! ## The exempt classes -/

theorem classR_lt (r : Word) : machineClosed.classR r < 9 := by
  obtain ⟨_, hr, _, hd, _⟩ := machineClosed.wellFormed_spec 2 hwf
  exact machineClosed.classR_lt hr hd r

theorem blank_left : ∀ l : Word, machineClosed.classL l = 0 → SameCells l []
  | [], _ => SameCells.refl _
  | x :: l, h => by
    have chk : ∀ (a : Fin 8) (x : Fin 2), machineClosed.dL a.val x.val = 0 →
        x = O ∧ a.val = 0 := by decide +kernel
    obtain ⟨rfl, e⟩ := chk ⟨_, classL_lt l⟩ x h
    exact (blank_left l e).blank_cons

theorem right_word (r : Word) (h : machineClosed.classR r = 3) :
    ∃ y, SameCells r (I :: I :: O :: y) := by
  have pad3 : ∀ r : Word, ∃ x y z w, SameCells r (x :: y :: z :: w) := by
    rintro (_ | ⟨x, _ | ⟨y, _ | ⟨z, w⟩⟩⟩)
    · exact ⟨O, O, O, [], (sameCells_append_replicate [] 3).symm⟩
    · exact ⟨x, O, O, [], (sameCells_append_replicate [x] 2).symm⟩
    · exact ⟨x, y, O, [], (sameCells_append_replicate [x,y] 1).symm⟩
    · exact ⟨x, y, z, w, SameCells.refl _⟩
  have chk : ∀ (a : Fin 9) (x y z : Fin 2),
      machineClosed.dR (machineClosed.dR (machineClosed.dR a.val z.val) y.val) x.val = 3 →
      x = I ∧ y = I ∧ z = O := by decide +kernel
  obtain ⟨x, y, z, w, hw⟩ := pad3 r
  rw [machineClosed.classR_same rfl hw] at h
  obtain ⟨rfl, rfl, rfl⟩ := chk ⟨_, classR_lt w⟩ x y z h
  exact ⟨w, hw⟩

theorem exempt_settles (q : Fin 4) (t : Tape 2)
    (h : (machineClosed.mark machineExempt).inN q t = true) : Settles (.running q t) := by
  have chk : ∀ (a : Fin 8) (q : Fin 4) (s : Fin 2) (b : Fin 9),
      machineExempt a.val q.val s.val b.val = true →
      q = 1 ∧ s = O ∧ a.val = 0 ∧ b.val = 3 := by decide +kernel
  obtain ⟨l, s, r⟩ := t
  rw [Mitm.mark_inN] at h
  obtain ⟨rfl, rfl, hl, hr⟩ := chk ⟨_, classL_lt l⟩ q s ⟨_, classR_lt r⟩ h
  obtain ⟨w, hw⟩ := right_word r hr
  exact (Rank.reaches_settled_congr hwf machine (c := .running 1 ⟨l, O, r⟩)
    (c' := visit w) ⟨rfl, rfl, blank_left l hl, hw⟩).2 (good_all w 0)

def decider : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches machineClosed machine
    (Rank.reaches_of_check_exempt machineClosed_check machineRank_check exempt_settles)

theorem decided_table : MachineDecidedBy machine decider := machine_decided_of_exempt exempt_settles

/-- All starts of `---1LB_1LC1RD_1RD0LD_1LA0RB`. -/
theorem decided : MachineDecidedBy (TM.ofCode 4 2 258410376) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact decided_table

end Decidability.M4N2.Narrow.N34

namespace Decidability.M4N2.Narrow.N28

open Utmost

def decide28 : Fin 4 → Tape 2 → Bool := decider N34.decider

/-- All starts of `---1LB_1LC1RD_1RA0LD_1LA0RB`. -/
theorem decided : MachineDecidedBy (TM.ofCode 4 2 258395637) decide28 := by
  rw [← code_eq, TM.ofCode_code]
  exact decided_of N34.decided_table

end Decidability.M4N2.Narrow.N28
