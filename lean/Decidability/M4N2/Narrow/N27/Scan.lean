import Decidability.M4N2.Narrow.N27.Clean

/-!
# Left scans of #27

Enter C on `00w`. An exit in C leaves `0x` and an exit in D
leaves `x`, measured from the old head leftwards. The call on x
in the nested rule is shorter by one bit.
-/

namespace Decidability.M4N2.Narrow.N27

open Out

inductive Scan : Word → Out → Prop where
  | nil : Scan [] stop
  | zero : Scan [O] stop
  | two : Scan [O, O] stop
  | endOne : Scan [O, I] stop
  | halt : Scan (Z (I :: w)) stop
  | one : Scan (I :: w) (d (P (I :: w)))
  | single : Scan (Z w) u → Scan (O :: I :: O :: w) (turn u)
  | pair : Scan (O :: w) u → Scan (O :: P w) (turn (turn u))
  | cut : Scan w stop → Scan (T w) stop
  | reset : Scan w (c x) → Scan (T w) (d (P (Z x)))
  | nest : Scan w (d x) → Scan x u → Scan (T w) (turn u)

variable {w x : Word} {u : Out}

def Size (w : Word) : Out → Prop
  | stop => True
  | c x => x.length = w.length + 1
  | d x => x.length = w.length + 2

theorem Scan.size (h : Scan w u) : Size w u := by
  induction h with
  | nil | zero | two | endOne | halt | cut => trivial
  | one => rfl
  | @single w u _ g | @pair w u _ g =>
    cases u <;> simp only [Size, turn, P, Z, List.length_cons] at * <;> first | trivial | omega
  | reset _ g =>
    simp only [Size, T, P, Z, List.length_cons] at *
    omega
  | @nest w x u _ _ g h =>
    cases u <;> simp only [Size, turn, T, Z, List.length_cons] at * <;> first | trivial | omega

theorem scans (w : Word) : ∃ u, Scan w u := by
  generalize he : w.length = n
  induction n using Nat.strongRecOn generalizing w with
  | _ n prev =>
    match w with
    | [] => exact ⟨_, .nil⟩
    | i :: w =>
      rcases bit i with rfl | rfl
      · match w with
        | [] => exact ⟨_, .zero⟩
        | j :: w =>
          rcases bit j with rfl | rfl
          · match w with
            | [] => exact ⟨_, .two⟩
            | k :: w =>
              rcases bit k with rfl | rfl
              · have e : w.length + 3 = n := he
                obtain ⟨u, g⟩ := prev _ (by show w.length < n; omega) w rfl
                cases u with
                | stop => exact ⟨_, .cut g⟩
                | c x => exact ⟨_, .reset g⟩
                | d x =>
                  have e' : x.length = w.length + 2 := g.size
                  obtain ⟨u, h⟩ := prev _ (by show x.length < n; omega) x rfl
                  exact ⟨_, .nest g h⟩
              · exact ⟨_, .halt⟩
          · match w with
            | [] => exact ⟨_, .endOne⟩
            | k :: w =>
              have e : w.length + 3 = n := he
              rcases bit k with rfl | rfl
              · obtain ⟨u, g⟩ := prev (w.length+2) (by omega) (Z w) rfl
                exact ⟨_, .single g⟩
              · obtain ⟨u, g⟩ := prev (w.length+1) (by omega) (O :: w) rfl
                exact ⟨_, .pair g⟩
      · exact ⟨_, .one⟩

def Cert (w : Word) : Out → Prop
  | stop => True
  | c x => odd x = 0 ∧ cost x ≤ cost w ∧ (cost x = cost w → Clean w (c x))
  | d x => odd x = 0 ∧ cost x ≤ cost w ∧ (cost x = cost w → Clean w (d x))

theorem Scan.cert (p : Scan w u) : Cert w u := by
  induction p with
  | nil | zero | two | endOne | halt | cut => trivial
  | one => exact ⟨rfl, Nat.le_refl _, fun _ => .one⟩
  | @single w u _ g =>
    cases u with
    | stop => trivial
    | c x =>
      have lt : cost (Z x) < cost (O :: I :: O :: w) := by
        have h := g.2.1
        rw [cost_Z] at h
        rw [cost_Z, cost_O, cost_IO]
        omega
      exact ⟨(odd_Z _).trans g.1, Nat.le_of_lt lt, fun e => (Nat.ne_of_lt lt e).elim⟩
    | d x =>
      have lt : cost x < cost (O :: I :: O :: w) := by
        have h := g.2.1
        rw [cost_Z] at h
        rw [cost_O, cost_IO]
        omega
      exact ⟨g.1, Nat.le_of_lt lt, fun e => (Nat.ne_of_lt lt e).elim⟩
  | @pair w u _ g =>
    cases u with
    | stop => trivial
    | c x =>
      have h := g.2.1
      rw [cost_O] at h
      refine ⟨(odd_Z _).trans g.1, ?_, ?_⟩
      · rw [cost_Z, cost_O, cost_P]; omega
      · intro e
        rw [cost_Z, cost_O, cost_P] at e
        exact .pair (g.2.2 (by rw [cost_O]; omega))
    | d x =>
      have h := g.2.1
      rw [cost_O] at h
      refine ⟨(odd_Z _).trans g.1, ?_, ?_⟩
      · rw [cost_Z, cost_O, cost_P]; omega
      · intro e
        rw [cost_Z, cost_O, cost_P] at e
        have eq := (g.2.2 (by rw [cost_O]; omega)).parity.1
        rw [odd_O] at eq
        exfalso
        omega
  | @reset w x _ g =>
    have h := g.2.1
    refine ⟨rfl, ?_, ?_⟩
    · rw [cost_P, cost_Z, odd_Z, g.1, cost_T]; exact h
    · intro e
      rw [cost_P, cost_Z, odd_Z, g.1, cost_T] at e
      exact .reset (g.2.2 e)
  | @nest w x u _ s g h =>
    have le := g.2.1
    cases u with
    | stop => trivial
    | c y =>
      have l := h.2.1
      refine ⟨(odd_Z _).trans h.1, ?_, ?_⟩
      · rw [cost_Z, cost_T]; exact Nat.le_trans l le
      · intro e
        rw [cost_Z, cost_T] at e
        obtain ⟨v, rfl⟩ := (g.2.2 (by omega)).d_head
        cases s
    | d y =>
      have l := h.2.1
      refine ⟨h.1, ?_, ?_⟩
      · rw [cost_T]; exact Nat.le_trans l le
      · intro e
        rw [cost_T] at e
        have a := g.2.2 (by omega)
        obtain ⟨v, rfl⟩ := a.d_head
        cases s with
        | one => exact .stretch a

/-- Every clean rule is realized and spends no run cost. -/
theorem Clean.realize (h : Clean w u) : Scan w u ∧ cost (restart u) = cost w := by
  induction h with
  | one => exact ⟨.one, by rw [restart, cost_O, cost_P_I]⟩
  | pair h ih =>
    refine ⟨.pair ih.1, ?_⟩
    have e := h.parity.1
    rw [odd_O] at e
    have g := ih.2
    rw [restart, cost_O] at g
    rw [restart, cost_Z, cost_O, cost_P, g]
    omega
  | stretch h ih =>
    obtain ⟨v, rfl⟩ := h.d_head
    refine ⟨.nest ih.1 .one, ?_⟩
    have g := ih.2
    rw [restart, cost_O] at g
    rw [restart, cost_P, odd_P, cost_T]
    exact g
  | reset h ih =>
    refine ⟨.reset ih.1, ?_⟩
    rw [restart, cost_O, cost_P, cost_Z, odd_Z, h.parity.2, cost_T]
    exact ih.2

end Decidability.M4N2.Narrow.N27
