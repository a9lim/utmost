/-!
# Left scans for #1

With the nearest cell first, scan a on w starts in A on 1w with
right half r. Scan e on w starts in C on w with right half 10r.
Their returns to the right in D have left half x and 1x respectively.

Use none to propagate a halt or entry into the closed set through
a composition. The special 1011 input to e enters the glider.
-/

namespace Decidability.M4N2.Few.F1

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)
abbrev Result := Option Word

def push : Result → Result := Option.map (I :: ·)

inductive Phase where
  | a | e
  deriving DecidableEq, Repr

open Phase

inductive Scan : Phase → Result → Result → Prop where
  | skip : Scan p none none
  | nil : Scan p (some []) (some [O,I])
  | zero : Scan p (some (O :: w)) (some (O :: I :: w))
  | next : Scan e (some w) r → Scan a (some (I :: w)) (push r)
  | one : Scan e (some [I]) none
  | iz : Scan e (some [I,O]) none
  | izz : Scan e (some (I :: O :: O :: w)) none
  | glide : Scan e (some [I,O,I,I]) none
  | short : Scan a (some w) u → Scan e u r → Scan e (some (I :: I :: w)) (push r)
  | long : Scan a (some w) u → Scan a u v → Scan e v r →
      Scan e (some (I :: O :: I :: w)) (push r)

theorem bit (i : Fin 2) : i = O ∨ i = I :=
  (by decide : ∀ i : Fin 2, i = O ∨ i = I) i

/-- A proof-producing evaluator for the small cases. Outer none
means it ran out of fuel. A successful evaluation may give a stop. -/
def run (n : Nat) (p : Phase) (x : Result) : Option {y // Scan p x y} := by
  match n with
  | 0 => exact none
  | k+1 =>
    match x with
    | none => exact some ⟨_, .skip⟩
    | some [] => exact some ⟨_, .nil⟩
    | some (i :: w) =>
      if h : i = O then
        subst i
        exact some ⟨_, .zero⟩
      else
        have hi := (bit i).resolve_left h
        subst i
        match p with
        | a => exact do
          let ⟨_, s⟩ ← run k e (some w)
          return ⟨_, .next s⟩
        | e =>
          match w with
          | [] => exact some ⟨_, .one⟩
          | i :: w =>
            if h : i = O then
              subst i
              match w with
              | [] => exact some ⟨_, .iz⟩
              | i :: w =>
                if h : i = O then
                  subst i
                  exact some ⟨_, .izz⟩
                else
                  have hi := (bit i).resolve_left h
                  subst i
                  if h : w = [I] then
                    subst w
                    exact some ⟨_, .glide⟩
                  else
                    exact do
                      let ⟨u, s⟩ ← run k a (some w)
                      let ⟨v, t⟩ ← run k a u
                      let ⟨_, b⟩ ← run k e v
                      return ⟨_, .long s t b⟩
            else
              have hi := (bit i).resolve_left h
              subst i
              exact do
                let ⟨u, s⟩ ← run k a (some w)
                let ⟨_, t⟩ ← run k e u
                return ⟨_, .short s t⟩
termination_by structural n

end Decidability.M4N2.Few.F1
