/-!
# A finite transduction for #57

The main pass G runs at B on a blank to the right of a word
`1w` (nearest cell first), leaving a word `1x` before B reaches
the next blank. None means that the pass halts or goes on
forever. P runs G twice. L handles excess zeros before a 1.
-/

namespace Decidability.M4N2.Narrow.N57

abbrev Word := List (Fin 2)
abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Out := Option Word

theorem bit (a : Fin 2) : a = O ∨ a = I :=
  (by decide : ∀ a : Fin 2, a = O ∨ a = I) a

def put (v : Word) (x : Out) : Out := x.map (v ++ ·)

inductive Mode where
  | g | p | l

open Mode

inductive Eval : Mode → Word → Out → Prop where
  | gNil : Eval g [] none
  | gO : Eval g [O] none
  | gOO : Eval g [O,O] none
  | gOI : Eval g (O :: I :: w) none
  | gI : Eval g (I :: w) (some (O :: O :: w))
  | gOOI : Eval g w x → Eval g (O :: O :: I :: w) (put [I,O,O] x)
  | gOOO : Eval l w x → Eval g (O :: O :: O :: w) (put [I] x)
  | lNil : Eval l [] none
  | lO : Eval l w x → Eval l (O :: w) (put [I] x)
  | lI : Eval p w x → Eval l (I :: w) (put [O,O] x)
  | pNil : Eval p [] none
  | pO : Eval p [O] none
  | pI : Eval p [I] none
  | pOO : Eval p [O,O] none
  | pOI : Eval p (O :: I :: w) none
  | pII : Eval g w x → Eval p (I :: I :: w) (put [I,O,O] x)
  | pIO : Eval l w x → Eval p (I :: O :: w) (put [I] x)
  | pOOI : Eval g w x → Eval p (O :: O :: I :: w) (put [O,O,O,O] x)
  | pOOO : Eval l w x → Eval p (O :: O :: O :: w) (put [O,O] x)

theorem eval (w : Word) (m) : ∃ x, Eval m w x := by
  match m, w with
  | g, [] => exact ⟨_, .gNil⟩
  | l, [] => exact ⟨_, .lNil⟩
  | p, [] => exact ⟨_, .pNil⟩
  | l, a :: v =>
    rcases bit a with rfl | rfl
    · obtain ⟨_, z⟩ := eval v l
      exact ⟨_, .lO z⟩
    · obtain ⟨_, z⟩ := eval v p
      exact ⟨_, .lI z⟩
  | g, a :: v =>
    rcases bit a with rfl | rfl
    · match v with
      | [] => exact ⟨_, .gO⟩
      | b :: v =>
        rcases bit b with rfl | rfl
        · match v with
          | [] => exact ⟨_, .gOO⟩
          | c :: v =>
            rcases bit c with rfl | rfl
            · obtain ⟨_, z⟩ := eval v l
              exact ⟨_, .gOOO z⟩
            · obtain ⟨_, z⟩ := eval v g
              exact ⟨_, .gOOI z⟩
        · exact ⟨_, .gOI⟩
    · exact ⟨_, .gI⟩
  | p, a :: v =>
    rcases bit a with rfl | rfl
    · match v with
      | [] => exact ⟨_, .pO⟩
      | b :: v =>
        rcases bit b with rfl | rfl
        · match v with
          | [] => exact ⟨_, .pOO⟩
          | c :: v =>
            rcases bit c with rfl | rfl
            · obtain ⟨_, z⟩ := eval v l
              exact ⟨_, .pOOO z⟩
            · obtain ⟨_, z⟩ := eval v g
              exact ⟨_, .pOOI z⟩
        · exact ⟨_, .pOI⟩
    · match v with
      | [] => exact ⟨_, .pI⟩
      | b :: v =>
        rcases bit b with rfl | rfl
        · obtain ⟨_, z⟩ := eval v l
          exact ⟨_, .pIO z⟩
        · obtain ⟨_, z⟩ := eval v g
          exact ⟨_, .pII z⟩
termination_by w.length

end Decidability.M4N2.Narrow.N57
