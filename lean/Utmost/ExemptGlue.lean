import Utmost.Steps

/-!
# Exempt classes at a frontier: from classes to tapes

A three-part certificate (`Utmost/Exempt.lean`) leaves one obligation to the hand proof: every
configuration in a class of the exempt set `E` halts or enters the closed set `A`
(`Rank.reaches_of_check_exempt`'s `hE`). The usual exempt set is a frontier: the head on a
blank with only blanks to its right (`ABCD:.*[0]` in the rank search's notation), or to its
left (`ABCD:[0].*`), sometimes in one state with a fixed word next to the head
(`C:.*0101[0]`). The hand proof is about tapes of that shape, and the glue from classes to
tapes is the same finite check every time. This file does it once.

- `Mitm.readL`, `Mitm.readR`: the class of `u ++ l` is `readL (classL l) u`.
- `Mitm.blankR` checks that class `0` of the right automaton holds only blank half-tapes
  (`eq_replicate_of_classR`, `sameCells_nil_of_classR`), and `blankL` the same on the left.
- `Mitm.startsL A n P u` checks that every left half-tape whose class satisfies `P` begins
  with `u`, nearest cell first, up to blanks beyond its end (`starts_of_classL`); `startsR` is
  the mirror image.
- `Mitm.noneL A P` and `noneR` check that no class satisfies `P` (`noneL_spec`).
- `Mitm.frontierR A m n E` checks that every class of `E` has the head on a blank and the
  right half-tape blank, and `frontierAtR A m n E q₀ u` adds that each is in state `q₀` with
  `u` next to the head on the left. `frontierL` and `frontierAtL` are the mirror images.
- `Rank.exempt_frontierR` and `Rank.exempt_frontierR_at` turn the obligation `hE` into one
  about the configurations `(q, ⟨l, 0, []⟩)` or `(q₀, ⟨u ++ w, 0, []⟩)`, given the check;
  `Rank.exempt_frontierL` and `Rank.exempt_frontierL_at` likewise on the left.
- `Mitm.exempt_frontierR` and `Mitm.exempt_frontierL` are the same for any property of
  configurations, with the blank side written out as `0^k` for every `k`;
  `Mitm.exempt_frontierR_at` and `Mitm.exempt_frontierL_at` for any property that does not see
  blanks written out, halting among them (`haltsFrom_congr`).

The checks are Boolean, over the finite tables, so a call site proves one by `decide +kernel`.
-/

namespace Utmost

namespace Mitm

variable {n : Nat} [NeZero n]

/-! ## Half-tapes of a class -/

/-- The class of the left automaton after reading `u`, nearest cell first, on top of a
    half-tape of class `a`. -/
def readL (A : Mitm) (a : Nat) : List (Fin n) → Nat
  | [] => a
  | x :: u => A.dL (A.readL a u) x.val

/-- The same for the right automaton. -/
def readR (A : Mitm) (b : Nat) : List (Fin n) → Nat
  | [] => b
  | x :: v => A.dR (A.readR b v) x.val

omit [NeZero n] in
theorem classL_append (A : Mitm) (u l : List (Fin n)) :
    A.classL (u ++ l) = A.readL (A.classL l) u := by
  induction u with
  | nil => rfl
  | cons x u ih => show A.dL (A.classL (u ++ l)) x.val = _; rw [ih]; rfl

omit [NeZero n] in
theorem classR_append (A : Mitm) (v r : List (Fin n)) :
    A.classR (v ++ r) = A.readR (A.classR r) v := by
  induction v with
  | nil => rfl
  | cons x v ih => show A.dR (A.classR (v ++ r)) x.val = _; rw [ih]; rfl

/-- No step of the right automaton lands in class `0` except a blank read in class `0`. -/
def blankR (A : Mitm) (n : Nat) : Bool :=
  allFin A.kR fun b => allFin n fun x => A.dR b.val x.val != 0 || (b.val == 0 && x.val == 0)

/-- The same for the left automaton. -/
def blankL (A : Mitm) (n : Nat) : Bool :=
  allFin A.kL fun a => allFin n fun x => A.dL a.val x.val != 0 || (a.val == 0 && x.val == 0)

/-- Right half-tapes of class `0` are blank. -/
theorem eq_replicate_of_classR {A : Mitm} (hA : A.wellFormed n = true)
    (hz : A.blankR n = true) : ∀ {r : List (Fin n)}, A.classR r = 0 →
      r = List.replicate r.length (blank n)
  | [], _ => rfl
  | x :: r, h => by
    obtain ⟨_, hR, _, hdR, _, _⟩ := A.wellFormed_spec n hA
    have hx := (allFin_eq_true_iff.mp ((allFin_eq_true_iff.mp hz) ⟨_, A.classR_lt hR hdR r⟩)) x
    have h' : A.dR (A.classR r) x.val = 0 := h
    simp only [h', bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hx
    have e : x = blank n := Fin.ext hx.2
    subst e
    exact congrArg (blank n :: ·) (eq_replicate_of_classR hA hz hx.1)

/-- Left half-tapes of class `0` are blank. -/
theorem eq_replicate_of_classL {A : Mitm} (hA : A.wellFormed n = true)
    (hz : A.blankL n = true) : ∀ {l : List (Fin n)}, A.classL l = 0 →
      l = List.replicate l.length (blank n)
  | [], _ => rfl
  | x :: l, h => by
    obtain ⟨hL, _, hdL, _, _, _⟩ := A.wellFormed_spec n hA
    have hx := (allFin_eq_true_iff.mp ((allFin_eq_true_iff.mp hz) ⟨_, A.classL_lt hL hdL l⟩)) x
    have h' : A.dL (A.classL l) x.val = 0 := h
    simp only [h', bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hx
    have e : x = blank n := Fin.ext hx.2
    subst e
    exact congrArg (blank n :: ·) (eq_replicate_of_classL hA hz hx.1)

/-- Written-out blanks are a blank half-tape. -/
theorem sameCells_replicate_nil (k : Nat) :
    SameCells (List.replicate k (blank n)) [] :=
  sameCells_append_replicate [] k

theorem sameCells_nil_of_classR {A : Mitm} (hA : A.wellFormed n = true)
    (hz : A.blankR n = true) {r : List (Fin n)} (h : A.classR r = 0) : SameCells r [] := by
  rw [eq_replicate_of_classR hA hz h]
  exact sameCells_replicate_nil _

theorem sameCells_nil_of_classL {A : Mitm} (hA : A.wellFormed n = true)
    (hz : A.blankL n = true) {l : List (Fin n)} (h : A.classL l = 0) : SameCells l [] := by
  rw [eq_replicate_of_classL hA hz h]
  exact sameCells_replicate_nil _

/-- Every left half-tape whose class satisfies `P` begins with `u`, nearest cell first: the
    last step into `P` reads `u`'s first cell, the one before it `u`'s second, and so on. -/
def startsL (A : Mitm) (n : Nat) (P : Nat → Bool) : List (Fin n) → Bool
  | [] => true
  | x :: u =>
    allFin A.kL (fun a => allFin n fun y => !P (A.dL a.val y.val) || y.val == x.val) &&
      A.startsL n (fun a => P (A.dL a x.val)) u

/-- The same for right half-tapes. -/
def startsR (A : Mitm) (n : Nat) (P : Nat → Bool) : List (Fin n) → Bool
  | [] => true
  | x :: v =>
    allFin A.kR (fun b => allFin n fun y => !P (A.dR b.val y.val) || y.val == x.val) &&
      A.startsR n (fun b => P (A.dR b x.val)) v

/-- What `startsL` says: a left half-tape whose class satisfies `P` holds the cells of
    `u ++ w` for some `w`. -/
theorem starts_of_classL {A : Mitm} (hA : A.wellFormed n = true) :
    ∀ {P : Nat → Bool} {u l : List (Fin n)}, A.startsL n P u = true →
      P (A.classL l) = true → ∃ w, SameCells l (u ++ w)
  | _, [], l, _, _ => ⟨l, SameCells.refl _⟩
  | P, x :: u, l, hu, h => by
    simp only [startsL, Bool.and_eq_true, allFin_eq_true_iff] at hu
    obtain ⟨hx, hu⟩ := hu
    obtain ⟨hL, _, hdL, _, hL0, _⟩ := A.wellFormed_spec n hA
    cases l with
    | nil =>
      have h0 : P (A.dL 0 (blank n).val) = true := by
        show P (A.dL 0 0) = true
        rw [hL0]
        exact h
      have e := hx ⟨0, hL⟩ (blank n)
      simp only [h0, Bool.not_true, Bool.false_or, beq_iff_eq] at e
      have e' : x = blank n := (Fin.ext e).symm
      subst e'
      obtain ⟨w, hw⟩ := starts_of_classL hA (l := []) hu h0
      exact ⟨w, (SameCells.blank_cons hw.symm).symm⟩
    | cons y l =>
      have e := hx ⟨_, A.classL_lt hL hdL l⟩ y
      have h' : P (A.dL (A.classL l) y.val) = true := h
      simp only [h', Bool.not_true, Bool.false_or, beq_iff_eq] at e
      have e' : y = x := Fin.ext e
      subst e'
      obtain ⟨w, hw⟩ := starts_of_classL hA (l := l) hu h'
      exact ⟨w, hw.cons y⟩

/-- What `startsR` says. -/
theorem starts_of_classR {A : Mitm} (hA : A.wellFormed n = true) :
    ∀ {P : Nat → Bool} {v r : List (Fin n)}, A.startsR n P v = true →
      P (A.classR r) = true → ∃ w, SameCells r (v ++ w)
  | _, [], r, _, _ => ⟨r, SameCells.refl _⟩
  | P, x :: v, r, hv, h => by
    simp only [startsR, Bool.and_eq_true, allFin_eq_true_iff] at hv
    obtain ⟨hx, hv⟩ := hv
    obtain ⟨_, hR, _, hdR, _, hR0⟩ := A.wellFormed_spec n hA
    cases r with
    | nil =>
      have h0 : P (A.dR 0 (blank n).val) = true := by
        show P (A.dR 0 0) = true
        rw [hR0]
        exact h
      have e := hx ⟨0, hR⟩ (blank n)
      simp only [h0, Bool.not_true, Bool.false_or, beq_iff_eq] at e
      have e' : x = blank n := (Fin.ext e).symm
      subst e'
      obtain ⟨w, hw⟩ := starts_of_classR hA (r := []) hv h0
      exact ⟨w, (SameCells.blank_cons hw.symm).symm⟩
    | cons y r =>
      have e := hx ⟨_, A.classR_lt hR hdR r⟩ y
      have h' : P (A.dR (A.classR r) y.val) = true := h
      simp only [h', Bool.not_true, Bool.false_or, beq_iff_eq] at e
      have e' : y = x := Fin.ext e
      subst e'
      obtain ⟨w, hw⟩ := starts_of_classR hA (r := r) hv h'
      exact ⟨w, hw.cons y⟩

/-- No class of the left automaton satisfies `P`. -/
def noneL (A : Mitm) (P : Nat → Bool) : Bool := allFin A.kL fun a => !P a.val

/-- No class of the right automaton satisfies `P`. -/
def noneR (A : Mitm) (P : Nat → Bool) : Bool := allFin A.kR fun b => !P b.val

omit [NeZero n] in
theorem noneL_spec {A : Mitm} (hA : A.wellFormed n = true) {P : Nat → Bool}
    (h : A.noneL P = true) (l : List (Fin n)) : P (A.classL l) = false := by
  obtain ⟨hL, _, hdL, _, _, _⟩ := A.wellFormed_spec n hA
  have e := (allFin_eq_true_iff.mp h) ⟨_, A.classL_lt hL hdL l⟩
  simpa using e

omit [NeZero n] in
theorem noneR_spec {A : Mitm} (hA : A.wellFormed n = true) {P : Nat → Bool}
    (h : A.noneR P = true) (r : List (Fin n)) : P (A.classR r) = false := by
  obtain ⟨_, hR, _, hdR, _, _⟩ := A.wellFormed_spec n hA
  have e := (allFin_eq_true_iff.mp h) ⟨_, A.classR_lt hR hdR r⟩
  simpa using e

/-! ## Exempt sets at a frontier -/

/-- Every class marked by `E` has the head on a blank and a right half-tape of class `0`, and
    class `0` holds only blank right half-tapes (`ABCD:.*[0]`). -/
def frontierR (A : Mitm) (m n : Nat) (E : Nat → Nat → Nat → Nat → Bool) : Bool :=
  A.blankR n && allFin A.kL fun a => allFin m fun q => allFin n fun s => allFin A.kR fun b =>
    !E a.val q.val s.val b.val || (s.val == 0 && b.val == 0)

/-- The same on the left (`ABCD:[0].*`). -/
def frontierL (A : Mitm) (m n : Nat) (E : Nat → Nat → Nat → Nat → Bool) : Bool :=
  A.blankL n && allFin A.kL fun a => allFin m fun q => allFin n fun s => allFin A.kR fun b =>
    !E a.val q.val s.val b.val || (s.val == 0 && a.val == 0)

/-- Every class marked by `E` has machine state `q₀`. -/
def onlyState (A : Mitm) (m n : Nat) (E : Nat → Nat → Nat → Nat → Bool) (q₀ : Nat) : Bool :=
  allFin A.kL fun a => allFin m fun q => allFin n fun s => allFin A.kR fun b =>
    !E a.val q.val s.val b.val || q.val == q₀

/-- `frontierR`, with every class in state `q₀` and `u` next to the head on the left
    (`C:.*0101[0]` for `q₀ = 2` and `u = [1, 0, 1, 0]`). -/
def frontierAtR (A : Mitm) (m n : Nat) (E : Nat → Nat → Nat → Nat → Bool) (q₀ : Nat)
    (u : List (Fin n)) : Bool :=
  A.frontierR m n E && A.onlyState m n E q₀ && A.startsL n (fun a => E a q₀ 0 0) u

/-- `frontierL`, with every class in state `q₀` and `v` next to the head on the right
    (`C:[0]100.*` for `q₀ = 2` and `v = [1, 0, 0]`). -/
def frontierAtL (A : Mitm) (m n : Nat) (E : Nat → Nat → Nat → Nat → Bool) (q₀ : Nat)
    (v : List (Fin n)) : Bool :=
  A.frontierL m n E && A.onlyState m n E q₀ && A.startsR n (fun b => E 0 q₀ 0 b) v

variable {m : Nat}

/-- The exempt obligation at the right frontier, for any property `P` of configurations: it
    is enough to prove `P` at `(q, ⟨l, 0, 0^k⟩)` for the left half-tapes `l` whose class `E`
    marks. -/
theorem exempt_frontierR {A : Mitm} {E : Nat → Nat → Nat → Nat → Bool}
    {P : Fin m → Tape n → Prop} (hA : A.wellFormed n = true) (hE : A.frontierR m n E = true)
    (h : ∀ (q : Fin m) (l : List (Fin n)) (k : Nat), E (A.classL l) q.val 0 0 = true →
      P q ⟨l, blank n, List.replicate k (blank n)⟩) :
    ∀ (q : Fin m) (t : Tape n), (A.mark E).inN q t = true → P q t := by
  intro q t hin
  obtain ⟨l, s, r⟩ := t
  rw [mark_inN] at hin
  obtain ⟨hL, hR, hdL, hdR, _, _⟩ := A.wellFormed_spec n hA
  simp only [frontierR, Bool.and_eq_true, allFin_eq_true_iff] at hE
  have e := hE.2 ⟨_, A.classL_lt hL hdL l⟩ q s ⟨_, A.classR_lt hR hdR r⟩
  simp only [hin, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at e
  have hs : s = blank n := Fin.ext e.1
  subst hs
  rw [eq_replicate_of_classR hA hE.1 e.2]
  refine h q l r.length ?_
  rw [e.2] at hin
  exact hin

/-- The same on the left: `P` at `(q, ⟨0^k, 0, r⟩)` for the right half-tapes `r` whose class
    `E` marks. -/
theorem exempt_frontierL {A : Mitm} {E : Nat → Nat → Nat → Nat → Bool}
    {P : Fin m → Tape n → Prop} (hA : A.wellFormed n = true) (hE : A.frontierL m n E = true)
    (h : ∀ (q : Fin m) (r : List (Fin n)) (k : Nat), E 0 q.val 0 (A.classR r) = true →
      P q ⟨List.replicate k (blank n), blank n, r⟩) :
    ∀ (q : Fin m) (t : Tape n), (A.mark E).inN q t = true → P q t := by
  intro q t hin
  obtain ⟨l, s, r⟩ := t
  rw [mark_inN] at hin
  obtain ⟨hL, hR, hdL, hdR, _, _⟩ := A.wellFormed_spec n hA
  simp only [frontierL, Bool.and_eq_true, allFin_eq_true_iff] at hE
  have e := hE.2 ⟨_, A.classL_lt hL hdL l⟩ q s ⟨_, A.classR_lt hR hdR r⟩
  simp only [hin, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at e
  have hs : s = blank n := Fin.ext e.1
  subst hs
  rw [eq_replicate_of_classL hA hE.1 e.2]
  refine h q r l.length ?_
  rw [e.2] at hin
  exact hin

omit [NeZero n] in
/-- A class `E` marks in the state `onlyState` names. -/
theorem state_of_onlyState {A : Mitm} {E : Nat → Nat → Nat → Nat → Bool} {q₀ : Nat}
    (hE : A.onlyState m n E q₀ = true) {q : Fin m} {a b : Nat}
    (ha : a < A.kL) (hb : b < A.kR) (s : Fin n) (h : E a q.val s.val b = true) : q.val = q₀ := by
  have e := (allFin_eq_true_iff.mp ((allFin_eq_true_iff.mp ((allFin_eq_true_iff.mp
    ((allFin_eq_true_iff.mp hE) ⟨a, ha⟩)) q)) s)) ⟨b, hb⟩
  simp only [h, Bool.not_true, Bool.false_or, beq_iff_eq] at e
  exact e

/-- The right frontier in one state `q₀` with `u` next to the head: it is enough to prove `P`
    at `(q₀, ⟨u ++ w, 0, []⟩)` for every `w`. -/
theorem exempt_frontierR_at {A : Mitm} {E : Nat → Nat → Nat → Nat → Bool}
    {P : Fin m → Tape n → Prop} (q₀ : Fin m) (u : List (Fin n)) (hA : A.wellFormed n = true)
    (hP : ∀ q {t t' : Tape n}, t.Same t' → P q t' → P q t)
    (hE : A.frontierAtR m n E q₀.val u = true) (h : ∀ w, P q₀ ⟨u ++ w, blank n, []⟩) :
    ∀ (q : Fin m) (t : Tape n), (A.mark E).inN q t = true → P q t := by
  simp only [frontierAtR, Bool.and_eq_true] at hE
  obtain ⟨⟨hF, hQ⟩, hU⟩ := hE
  refine exempt_frontierR hA hF fun q l k hq => ?_
  obtain ⟨hL, hR, hdL, _, _, _⟩ := A.wellFormed_spec n hA
  have e : q = q₀ := Fin.ext (state_of_onlyState hQ (A.classL_lt hL hdL l) hR (blank n) hq)
  subst e
  obtain ⟨w, hw⟩ := starts_of_classL hA (P := fun a => E a q.val 0 0) hU hq
  exact hP q (t' := ⟨u ++ w, blank n, []⟩) ⟨rfl, hw, sameCells_replicate_nil k⟩ (h w)

/-- The left frontier in one state `q₀` with `v` next to the head: it is enough to prove `P`
    at `(q₀, ⟨[], 0, v ++ w⟩)` for every `w`. -/
theorem exempt_frontierL_at {A : Mitm} {E : Nat → Nat → Nat → Nat → Bool}
    {P : Fin m → Tape n → Prop} (q₀ : Fin m) (v : List (Fin n)) (hA : A.wellFormed n = true)
    (hP : ∀ q {t t' : Tape n}, t.Same t' → P q t' → P q t)
    (hE : A.frontierAtL m n E q₀.val v = true) (h : ∀ w, P q₀ ⟨[], blank n, v ++ w⟩) :
    ∀ (q : Fin m) (t : Tape n), (A.mark E).inN q t = true → P q t := by
  simp only [frontierAtL, Bool.and_eq_true] at hE
  obtain ⟨⟨hF, hQ⟩, hV⟩ := hE
  refine exempt_frontierL hA hF fun q r k hq => ?_
  obtain ⟨hL, hR, _, hdR, _, _⟩ := A.wellFormed_spec n hA
  have e : q = q₀ := Fin.ext (state_of_onlyState hQ hL (A.classR_lt hR hdR r) (blank n) hq)
  subst e
  obtain ⟨w, hw⟩ := starts_of_classR hA (P := fun b => E 0 q.val 0 b) hV hq
  exact hP q (t' := ⟨[], blank n, v ++ w⟩) ⟨rfl, sameCells_replicate_nil k, hw⟩ (h w)

end Mitm

namespace Rank

variable {m n : Nat} [NeZero n]

/-- `Mitm.exempt_frontierR` for the decider's stopping set: the obligation `hE` of
    `reaches_of_check_exempt` from the configurations `(q, ⟨l, 0, []⟩)` whose left class `E`
    marks. -/
theorem exempt_frontierR {A : Mitm} {E : Nat → Nat → Nat → Nat → Bool} {M : TM m n}
    (hA : A.check M = true) (hE : A.frontierR m n E = true)
    (h : ∀ (q : Fin m) (l : List (Fin n)), E (A.classL l) q.val 0 0 = true →
      Reaches M (settled A) (.running q ⟨l, blank n, []⟩)) :
    ∀ (q : Fin m) (t : Tape n), (A.mark E).inN q t = true →
      Reaches M (settled A) (.running q t) :=
  Mitm.exempt_frontierR (P := fun q t => Reaches M (settled A) (.running q t))
    (Mitm.wellFormed_of_check hA) hE fun q l k hq =>
      Reaches.same hA (t' := ⟨l, blank n, []⟩)
        ⟨rfl, SameCells.refl _, Mitm.sameCells_replicate_nil k⟩ (h q l hq)

/-- The same on the left. -/
theorem exempt_frontierL {A : Mitm} {E : Nat → Nat → Nat → Nat → Bool} {M : TM m n}
    (hA : A.check M = true) (hE : A.frontierL m n E = true)
    (h : ∀ (q : Fin m) (r : List (Fin n)), E 0 q.val 0 (A.classR r) = true →
      Reaches M (settled A) (.running q ⟨[], blank n, r⟩)) :
    ∀ (q : Fin m) (t : Tape n), (A.mark E).inN q t = true →
      Reaches M (settled A) (.running q t) :=
  Mitm.exempt_frontierL (P := fun q t => Reaches M (settled A) (.running q t))
    (Mitm.wellFormed_of_check hA) hE fun q r k hq =>
      Reaches.same hA (t' := ⟨[], blank n, r⟩)
        ⟨rfl, Mitm.sameCells_replicate_nil k, SameCells.refl _⟩ (h q r hq)

/-- `Mitm.exempt_frontierR_at` for the decider's stopping set. -/
theorem exempt_frontierR_at {A : Mitm} {E : Nat → Nat → Nat → Nat → Bool} {M : TM m n}
    (q₀ : Fin m) (u : List (Fin n)) (hA : A.check M = true)
    (hE : A.frontierAtR m n E q₀.val u = true)
    (h : ∀ w, Reaches M (settled A) (.running q₀ ⟨u ++ w, blank n, []⟩)) :
    ∀ (q : Fin m) (t : Tape n), (A.mark E).inN q t = true →
      Reaches M (settled A) (.running q t) :=
  Mitm.exempt_frontierR_at (P := fun q t => Reaches M (settled A) (.running q t)) q₀ u
    (Mitm.wellFormed_of_check hA) (fun _ _ _ e h => Reaches.same hA e h) hE h

/-- `Mitm.exempt_frontierL_at` for the decider's stopping set. -/
theorem exempt_frontierL_at {A : Mitm} {E : Nat → Nat → Nat → Nat → Bool} {M : TM m n}
    (q₀ : Fin m) (v : List (Fin n)) (hA : A.check M = true)
    (hE : A.frontierAtL m n E q₀.val v = true)
    (h : ∀ w, Reaches M (settled A) (.running q₀ ⟨[], blank n, v ++ w⟩)) :
    ∀ (q : Fin m) (t : Tape n), (A.mark E).inN q t = true →
      Reaches M (settled A) (.running q t) :=
  Mitm.exempt_frontierL_at (P := fun q t => Reaches M (settled A) (.running q t)) q₀ v
    (Mitm.wellFormed_of_check hA) (fun _ _ _ e h => Reaches.same hA e h) hE h

end Rank

end Utmost
