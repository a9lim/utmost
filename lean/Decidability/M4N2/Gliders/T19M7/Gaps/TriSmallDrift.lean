import Decidability.M4N2.Gliders.T19M7.Gaps.TriLimitDrift

/-!
# Lifting a bounded M7 dependency search to all binary programs of a given size
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
  {a₁ a₂ d : Nat}

open Travel Double.Seven

open Dependency

theorem wrapped (a : Advances w) (h : w++p=wrap n s) :
    ∃ t, w=wrap n t ∧ s=t++p := by
  obtain ⟨y,a⟩ := a
  rw [Space.probe,put,List.append_nil] at a
  rcases Scan.leading w with ⟨j,rfl⟩|⟨j,u,rfl⟩
  · cases f : (put I j ([]:Word)).length with
    | zero => rw [f,Control.prefixJ] at a; contradiction
    | succ k => rw [f,Control.prefixJ,Sister.allzero] at a; contradiction
  rw [Control.put_append,List.cons_append] at h
  have t := congrArg (Control.runLength I) h
  rw [wrap,Space.read_all (by decide : I≠O),Space.read_all (by decide : I≠O)] at t
  obtain ⟨rfl,z⟩ := Prod.mk.inj (Option.some.inj t)
  cases u with
  | nil =>
    cases f : (put I (2*n+1) [O]).length with
    | zero => rw [f,Control.prefixJ] at a; contradiction
    | succ k =>
      rw [f,Control.prefixJ, Space.read_all (show I≠O by decide)] at a
      simp only [Option.bind_eq_bind,Option.bind_some,show (2*n+1)%2 ≠ 0 by omega,if_false] at a
      contradiction
  | cons b u =>
    rw [List.cons_append] at z
    cases z
    exact ⟨_,rfl,rfl⟩

theorem Writes.marked (g : Writes w p) (h : p≠[]) :
    ∃ n s, w=wrap n s ∧ LoopSite n s p := by
  cases e' : p.length with
  | zero => exact False.elim (h (List.length_eq_zero_iff.mp e'))
  | succ m =>
    rw [Writes,e'] at g
    obtain ⟨n,s,a,d⟩ := Lap.forward g (g.append p).adv
    obtain ⟨t,rfl,rfl⟩ := wrapped g.adv a
    exact ⟨_,_,rfl,h,.more (.marker _ _) (from_after d (by
      rw [wrap_length,wrap_length,List.length_append]; omega))⟩

theorem all_turns (p : O ∉ w) : w=bar w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases bit b with
    | inl z => cases z; exact (p List.mem_cons_self).elim
    | inr z =>
      cases z
      rw [List.length_cons,bar,put]
      exact congrArg (List.cons I) (ih (fun u => p (List.mem_cons_of_mem _ u)))

theorem Writes.fixed (a : Writes w p) (h : p≠[]) (l : w.length+p.length+1≤m)
    (c : IsSelf m) : nth p.length (Double.Seven.start w)=Double.Seven.start w := by
  obtain ⟨_,_,rfl,u⟩ := a.marked h
  have t := all_turns (only_sites u (u.within l) c)
  rw [March.num a,t,append_bar]

theorem low_cycle (l : 2^k ≤ n) (u : n < 2^(k+1)) (g : EvenFor (j+1) n)
    (p : nth (j+1) n % 2^(k+1)=n) (b : k+(j+1)+1≤m) (c : IsSelf m) :
    Cycle (j+1) n := by
  have d := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) l
  obtain ⟨w,rfl,rfl⟩ := digits_bound l u (g 0 (by omega))
  obtain ⟨q,h,a⟩ := (low_iff (w:=w++[O]) d).mpr ⟨g,p⟩
  refine ⟨d,?_,g⟩
  rw [← h]
  exact a.fixed (by rintro rfl; contradiction) (by omega) c

theorem growth (u : n < 2^k) (j : Nat) : nth j n < 2^(k+j) := by
  induction j with
  | zero => exact u
  | succ j ih =>
    rw [nth_sum, nth, nth, ← Nat.add_assoc, Nat.pow_succ]
    by_cases h : 0<nth j n
    · have := Double.Seven.bound h; omega
    · rw [show nth j n=0 by omega,Double.Seven.zero]; omega

theorem Cycle.below (p : Cycle (j+1) n) (u : n < 2^(k+1)) (b : k+j+1 ≤ m) : Below m n := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    by_cases h : i<j+1
    · exact Nat.lt_of_lt_of_le (growth u i)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    · rw [show i=j+1+(i-(j+1)) by omega,nth_sum,p.2.1]
      exact ih _ (by omega)

theorem low_classify (l : 2^k ≤ n) (u : n < 2^(k+1)) (g : EvenFor (j+1) n)
    (p : nth (j+1) n % 2^(k+1)=n) (b : k+(j+1)+1≤m) (c : IsSelf m) (t : Known m) :
    ∃ i, n=root i := by
  have r := low_cycle l u g p b c
  exact t.classify r (r.below u (by omega))

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap
