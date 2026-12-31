/-!
# Right scans of #54

D on w either settles or reaches the cell to its left in A with x,
in B with 0x, or in C with 00x. The whole returned word has the
same length as w. That bounds the nested scan too.
-/

namespace Decidability.M4N2.Narrow.N54

abbrev Word := List (Fin 2)
abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
def Z (w : Word) := O :: O :: w
def T (w : Word) := O :: Z w
def R (w : Word) := I :: O :: w
def M (w : Word) := I :: Z (Z w)

def blocks : Nat → Word → Word
  | 0, w => w
  | k+1, w => M (blocks k w)

theorem blocks_M (k w) : blocks k (M w) = blocks (k+1) w := by
  induction k with
  | zero => rfl
  | succ k h => exact congrArg M h

theorem bit (i : Fin 2) : i = O ∨ i = I :=
  (by decide : ∀ i : Fin 2, i = O ∨ i = I) i

inductive Out where
  | stop
  | a (x : Word)
  | b (x : Word)
  | c (x : Word)

open Out

/-- D on `00w` as a function of its return on w. -/
def two : Out → Out
  | stop | a _ => stop
  | b x => b (R x)
  | c x => b (T x)

/-- A D scan with a 1 waiting on the left. -/
def waitOne : Out → Out
  | stop | a _ => stop
  | b x => a (R x)
  | c x => a (T x)

inductive Scan : Word → Out → Prop where
  | nil : Scan [] stop
  | zero : Scan [O] stop
  | base : Scan (O :: I :: w) (b (O :: w))
  | two : Scan w u → Scan (Z w) (N54.two u)
  | cut : Scan w stop → Scan (I :: w) stop
  | ia : Scan w (a x) → Scan (I :: w) (b x)
  | ib : Scan w (b x) → Scan (I :: w) (c x)
  | ic : Scan w (c x) → Scan (Z x) u → Scan (I :: w) (waitOne u)

def Size (w : Word) : Out → Prop
  | stop => True
  | a x => x.length = w.length
  | b x => x.length + 1 = w.length
  | c x => x.length + 2 = w.length

variable {w x : Word} {u : Out}

theorem Scan.size (p : Scan w u) : Size w u := by
  induction p with
  | nil | zero | cut => trivial
  | base => rfl
  | @two w u _ h =>
    cases u <;> simp only [Size, N54.two, R, Z, T, List.length_cons] at * <;>
      first | trivial | omega
  | ia _ h | ib _ h =>
    simp only [Size, List.length_cons] at *
    omega
  | @ic w x u _ _ h g =>
    cases u <;> simp only [Size, waitOne, R, Z, T, List.length_cons] at * <;>
      first | trivial | omega

theorem scans (w : Word) : ∃ u, Scan w u := by
  generalize he : w.length = n
  induction n using Nat.strongRecOn generalizing w with
  | _ n prev =>
    match w with
    | [] => exact ⟨_, .nil⟩
    | i :: w =>
      have e : w.length + 1 = n := he
      rcases bit i with rfl | rfl
      · match w with
        | [] => exact ⟨_, .zero⟩
        | j :: w =>
          rcases bit j with rfl | rfl
          · have g : w.length + 2 = n := he
            obtain ⟨_, p⟩ := prev _ (by show w.length < n; omega) w rfl
            exact ⟨_, .two p⟩
          · exact ⟨_, .base⟩
      · obtain ⟨u, p⟩ := prev _ (by show w.length < n; omega) w rfl
        cases u with
        | stop => exact ⟨_, .cut p⟩
        | a x => exact ⟨_, .ia p⟩
        | b x => exact ⟨_, .ib p⟩
        | c x =>
          have g : x.length + 2 = w.length := p.size
          obtain ⟨_, f⟩ := prev (x.length+2) (by omega) (Z x) rfl
          exact ⟨_, .ic p f⟩

theorem zero_cases (w) : Scan (O :: w) stop ∨ ∃ x, Scan (O :: w) (b x) := by
  obtain ⟨u, p⟩ := scans (O :: w)
  cases p with
  | zero => exact .inl .zero
  | base => exact .inr ⟨_, .base⟩
  | @two _ u h =>
    cases u with
    | stop | a => exact .inl (.two h)
    | b | c => exact .inr ⟨_, .two h⟩

end Decidability.M4N2.Narrow.N54
