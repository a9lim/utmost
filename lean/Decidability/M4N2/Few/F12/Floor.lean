import Decidability.M4N2.Few.F12.Shape
import Decidability.M4N2.Few.F12.Total

/-!
# A sufficient condition for termination of #12

Start with only the shortest prefix that can make a given growth.
If its output cannot grow on its own, the next growth must use at
least one more command from the untouched suffix. This is the
floor lemma in the word model. `FloorExample` refutes it.
`Shortest` gives a weaker condition.
-/

namespace Decidability.M4N2.Few.F12

/-- The next growth must go deeper than this one. -/
def Floor : Prop := ∀ {k u}, Next u k → grow k.dropLast = none → grow u = none

theorem Next.unique {k u v} (h : Next u k) (p : Next v k) : u = v :=
  Option.some.inj ((grow_iff.mpr h).symm.trans (grow_iff.mpr p))

theorem Next.split {k u} (h : Next u k) :
    ∃ p a z, k = p ++ z ∧ u = a ++ z ∧ Next a p ∧ grow p.dropLast = none := by
  suffices ∀ n k u, k.length = n → Next u k →
      ∃ p a z, k = p ++ z ∧ u = a ++ z ∧ Next a p ∧ grow p.dropLast = none from
    this _ _ _ rfl h
  intro n
  induction n using Nat.strongRecOn with
  | _ n prev =>
    intro k u e g
    cases t : grow k.dropLast with
    | none => exact ⟨k,u,[],(List.append_nil _).symm,(List.append_nil _).symm,g,t⟩
    | some v =>
      have ne : k ≠ [] := by
        intro a
        subst k
        cases t
      have pos := List.length_pos_iff.mpr ne
      obtain ⟨p,a,z,j,rfl,b,f⟩ := prev k.dropLast.length
        (by rw [List.length_dropLast]; omega) _ _ rfl (grow_iff.mp t)
      have q := (grow_iff.mp t).append [k.getLast ne]
      rw [List.dropLast_concat_getLast] at q
      refine ⟨p,a,z ++ [k.getLast ne],?_,?_,b,f⟩
      · rw [← List.append_assoc, ← j, List.dropLast_concat_getLast]
      · rw [← List.append_assoc]
        exact g.unique q

theorem Floor.termination (hf : Floor) : Termination := by
  have main (n) : ∀ (k z : Stack), grow k = none → z.length = n → Acc Next (k ++ z) := by
    induction n using Nat.strongRecOn with
    | _ n prev =>
      intro k z hk hz
      constructor
      intro u g
      obtain ⟨p,a,s,e,rfl,b,h⟩ := g.split
      rcases List.append_eq_append_iff.mp e with ⟨t,rfl,rfl⟩ | ⟨t,rfl,_⟩
      · have ht : t ≠ [] := by
          intro eq
          subst t
          rw [List.append_nil] at b
          have bad := hk.symm.trans (grow_iff.mpr b)
          cases bad
        have pos := List.length_pos_iff.mpr ht
        rw [List.length_append] at hz
        exact prev s.length (by omega) a s (hf b h) rfl
      · have bad := hk.symm.trans (grow_iff.mpr (b.append t))
        cases bad
  exact ⟨fun k => main _ [] k rfl rfl⟩

theorem code_decided_of_floor (h : Floor) :
    Utmost.MachineDecidedBy (Utmost.TM.ofCode 4 2 837013561) (deciderOfTermination h.termination) :=
  code_decided_of_termination h.termination

end Decidability.M4N2.Few.F12
