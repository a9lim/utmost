import Decidability.M4N2.Gliders.T19M7.Settlement.TriStop

/-!
# Short binary programs for T19 trit data

All nonzero trit words of width d can be installed from N(ε) with
exactly d+1 bits. The entire program can use only turns and D ticks.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Stack

open W Result Joint Suffix

variable {x y z : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {P Q : Nat → Prop} {S T : Prop} {d : Option Nat}

open Cross Budget

theorem zeros_hit (n) : H (Block.zeros n e) hit := by
  induction n with
  | zero => exact .endWord
  | succ n ih => exact .zeroEnd ih

theorem narrow (g : Suffix.Run shift (exit e) w (exit x)) :
    width x < w.length ∨ H x hit := by
  rcases leading w with ⟨i,rfl⟩|⟨i,t,rfl⟩
  · rcases natCases i with ⟨r,rfl⟩|⟨r,rfl⟩
    · have h := (turns (b:=e) (x:=e) r).mp g
      cases Suffix.Run.det h (.nil _)
      exact .inr (zeros_hit _)
    · have h := (turn_odd (b:=e) (x:=e) r).mp g
      cases h.det (.nil _)
  · rcases natCases i with ⟨r,rfl⟩|⟨r,rfl⟩
    · have h := (turns (b:=e) (x:=e) r).mp g
      obtain ⟨_,u,f⟩ := onN.mp h
      cases u.unique (zeros_hit r)
      cases f.det (Engine.stopped e _)
    · have h := (turn_odd (b:=e) (x:=e) r).mp g
      have t := short (Cross.onD.mp h)
      rw [score,score,Reverse.width_empty] at t
      rw [length_put,List.length_cons]
      exact .inl (by omega)

theorem pred (x : W) : (∃ z, x=o z) ∨ ∃ z, shift z=x := by
  induction x with
  | e => exact .inr ⟨e,rfl⟩
  | o x => exact .inl ⟨_,rfl⟩
  | i x ih =>
    rcases ih with ⟨z,rfl⟩|⟨z,rfl⟩
    · exact .inr ⟨t z,rfl⟩
    · exact .inr ⟨o z,rfl⟩
  | t x => exact .inr ⟨i x,rfl⟩

theorem install_zeros (n : Nat) :
    ∃ w, Suffix.Run shift (exit e) w (nextW (Block.zeros (n+1) e)) ∧ w.length=2*n+1 :=
  ⟨put I (2*n+1) [],(turn_odd (b:=e) n).mpr (.nil _),by simp [length_put]⟩

theorem install (h : x≠e) :
    ∃ w, Suffix.Run shift (exit e) w (nextW x) ∧ w.length ≤ width x := by
  generalize he : width x=n
  induction n using Nat.strongRecOn generalizing x with
  | _ n ih =>
    rcases pred x with ⟨z,rfl⟩|⟨z,rfl⟩
    · rw [width] at he
      by_cases d : z=e
      · subst z; exact ⟨[I],.one (.nil _),by simp; omega⟩
      obtain ⟨w,p,l⟩ := ih (width z) (by omega) d rfl
      exact ⟨w++[I,I],Travel.runsTogether p (.one (.one (.nil _))),by simp; omega⟩
    · rcases Short.pick z with ⟨j,rfl⟩|a
      · cases j with
        | zero => contradiction
        | succ j =>
          obtain ⟨w,p,l⟩ := install_zeros j
          rw [shift,Reverse.width_empty] at he
          exact ⟨w++[O],Travel.runsTogether p (.zero (.skip _) (.nil _)),by simp; omega⟩
      · have d : width z<n := by
          have t : width (shift z)=width z+1 := Reverse.full a 1
          omega
        obtain ⟨w,p,l⟩ := ih (width z) d (a 0) rfl
        exact ⟨w++[O],Travel.runsTogether p (.zero (.skip _) (.nil _)),by simp; omega⟩

theorem header (x : W) :
    ∃ w, Suffix.Run shift (exit e) w (exit x) ∧ w.length ≤ width x+1 := by
  by_cases h : x=e
  · subst x; exact ⟨[],.nil _,Nat.zero_le _⟩
  obtain ⟨w,p,l⟩ := install h
  exact ⟨w++[I],Travel.runsTogether p (.one (.nil _)),by simp; omega⟩

def BinaryThrough (l : Nat) := ∀ w : Word, w.length ≤ l → ∃ t, J w t
def ArithmeticThrough (l : Nat) := ∀ n : Nat, 0<n → n ≤ 2^l → ∃ t, Double.A n t

theorem words_iff (k) : Through k ↔ BinaryThrough (k+1) := by
  constructor
  · intro p w l
    obtain ⟨v,f⟩ := run_total (exit e) w
    cases v with
    | hit =>
      obtain ⟨_,u⟩ := (return_iff f).mpr trivial
      exact ⟨_,u⟩
    | nextW =>
      exact ⟨_,(stop_iff f).mpr trivial⟩
    | exit x =>
      apply (can_run f).mpr
      rcases narrow f with a|a
      · exact p x (by omega)
      · exact ⟨_,.yes a⟩
  · intro p x l
    obtain ⟨w,f,t⟩ := header x
    exact (can_run f).mp (p _ (by omega))

theorem a_word (p : BinaryThrough k) (t : w.length ≤ k+1) :
    ∃ b, Double.A (Double.c w) b := by
  induction w with
  | nil => exact ⟨_,.one⟩
  | cons j w ih =>
    rw [List.length_cons] at t
    rcases bit j with rfl|rfl
    · obtain ⟨z,g⟩ := ih (by omega)
      have := Double.pos w
      rw [Double.co,show 2*Double.c w-1=2*(Double.c w-1)+1 by omega]
      exact ⟨_,.half (by rwa [Nat.sub_add_cancel (by omega)])⟩
    · obtain ⟨_,a⟩ := p _ (by omega : w.length≤k)
      rw [Double.ci]
      exact ⟨_,Double.forward a⟩

theorem arithmetic_iff (k) : Through k ↔ ArithmeticThrough (k+2) := by
  rw [words_iff]
  constructor
  · intro h n p r
    obtain ⟨w,rfl,l⟩ := digits p r
    exact a_word h l
  · intro h w l
    have := Double.Seven.sum w
    have := Double.pos w
    have := Nat.pow_le_pow_right (by decide : 0<2) l
    have a : 2*Double.c w ≤ 2^(k+2) := by rw [Nat.pow_succ]; omega
    obtain ⟨_,f⟩ := h _ (by omega) a
    obtain ⟨_,g,_⟩ := (Double.scan _).mp f
    exact ⟨_,g⟩

theorem all_iff : All ↔ TotalJ := by
  constructor
  · exact totalJ
  · intro p x
    obtain ⟨w,f,_⟩ := header x
    exact (can_run f).mp (p w)

theorem all_iff_A : All ↔ Double.TotalA := all_iff.trans Double.total.symm
theorem all_iff_scan : All ↔ Total .t19 := all_iff.trans total_iff

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Stack
