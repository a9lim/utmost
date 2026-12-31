import Decidability.M4N2.Counters.M4.Words

/-!
# Restricting the 010 branch of M4

If one scan returns in A and G on its remainder returns in B, the
second remainder lies in Zone. A G scan in Zone stays there, with
the stronger X form on a B return. This controls the otherwise
unrestricted suffix of an output 010y.
-/

namespace Decidability.M4N2.Counters.M4

open Out

inductive Zone : Word → Prop where
  | plain : Zone (O :: O :: I :: w)
  | block : Zone (X n t)
  | triple : Zone (U (X n t))

variable {w x y : Word} {r : Out}

def Stays : Out → Prop
  | stop => True
  | a x => Zone x
  | b x => ∃ j t, x = X j t

theorem Zone.scan (h : Zone w) (g : G w r) : Stays r := by
  cases h with
  | plain => rw [Scan.unique g (M4.plain _)]; exact Zone.plain
  | @block n t =>
    cases n with
    | zero => rw [Scan.unique g (M4.plain _)]; exact Zone.plain
    | succ => rw [Scan.unique g (paired _)]; exact Zone.triple
  | triple =>
    have p := (seq_of_scan g).block
    cases r with
    | stop => trivial
    | b => exact p
    | a =>
      obtain ⟨j, t, rfl⟩ := p
      exact Zone.block

theorem Zone.next (h : Zone w) (g : G w (a x)) : Zone x := h.scan g

theorem Zone.vb (h : Zone w) (g : G (V w) (b y)) : Zone y := by
  obtain ⟨x, z, p, q, t⟩ := v_b g
  exact ((h.next p).next q).next t

def After : Out → Prop
  | a x => ∀ y, G x (b y) → Zone y
  | _ => True

theorem after_flip (r) : After (flip r) := by
  cases r with
  | stop | a => trivial
  | b =>
    intro y p
    cases Scan.unique p (paired _)

theorem Scan.after (p : Scan w r) : After r := by
  induction p with
  | nil | zero | zi | one | ii | empty | cut | mid => trivial
  | zz | aa => exact after_flip _
  | rb =>
    intro y g
    cases Scan.unique g (M4.plain _)
  | @i w =>
    intro y g
    match w with
    | [] => cases Scan.unique g (.cut .zero)
    | u :: w =>
      rcases bit u with rfl | rfl
      · obtain ⟨j, t, rfl⟩ := (seq_of_scan g).block
        exact Zone.block
      · cases Scan.unique g (M4.plain _)
  | ab _ q ih _ =>
    intro y g
    exact (show Zone _ from ih _ q).vb g

theorem after (p : Scan w (a x)) (q : G x (b y)) : Zone y := p.after y q

end Decidability.M4N2.Counters.M4
