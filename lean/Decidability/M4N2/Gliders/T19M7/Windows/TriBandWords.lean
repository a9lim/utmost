import Decidability.M4N2.Gliders.T19M7.Windows.TriBandRun
import Decidability.M4N2.Gliders.T19M7.Programs.TriLanguage

/-!
# Regular languages of binary inputs selected by a finite observation

Words are read low bit first. After k bits the remaining information
is the parity of the number of zeros before a one, or dually the
number of ones before a zero.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Window

open Double Double.Seven Lap
variable {m n j k a b d r s p q z h i l t u : Nat}
local notation "F" => Double.Seven.B
local notation "G" => Lap.gap
open Timer (Reg Cat Star)
variable {L J : Word → Prop} {w x : Word}
local notation "V" => Double.Seven.value

theorem everything : Reg (fun _ => True) := by
  refine (Reg.star (.alt (.atom [O]) (.atom [I]))).of_iff ?_
  intro w
  refine ⟨fun _ => ?_,fun _ => trivial⟩
  induction w with
  | nil => exact .nil
  | cons a w ih =>
    apply Star.cons (x:=[a]) _ ih
    rcases bit a with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl

theorem guard_reg (b : Bool) (g : Reg L) : Reg (fun x => b=true ∧ L x) := by
  cases b with
  | true => exact g.of_iff (fun _ => ⟨And.right,fun p => ⟨rfl,p⟩⟩)
  | false => exact Reg.empty.of_iff (fun _ => ⟨(fun h => by cases h.1),False.elim⟩)

theorem branches (f : Word → Bool)
    (a : Reg (fun w => f (O::w)=true))
    (b : Reg (fun w => f (I::w)=true)) :
    Reg (fun w => f w=true) := by
  apply (Reg.alt (guard_reg (f []) (.atom []))
    (.alt (.cat (.atom [O]) a) (.cat (.atom [I]) b))).of_iff
  intro w
  constructor
  · intro h
    cases w with
    | nil => exact .inl ⟨h,rfl⟩
    | cons c w =>
      rcases bit c with rfl|rfl
      · exact .inr (.inl ⟨_,_,rfl,h,rfl⟩)
      · exact .inr (.inr ⟨_,_,rfl,h,rfl⟩)
  · rintro (⟨h,rfl⟩|⟨_,_,rfl,h,rfl⟩|⟨_,_,rfl,h,rfl⟩) <;> exact h

theorem twoStep {motive : Word → Prop} (nil : motive [])
    (singleton : ∀ a, motive [a])
    (cons : ∀ a b w, motive w → motive (a::b::w)) : ∀ w, motive w
 | [] => nil
 | [a] => singleton a
 | a::b::w => cons a b w (twoStep nil singleton cons w)

theorem base_reg (f : Word → Bool) (a b : Fin 2)
    (split : ∀ c : Fin 2, c=a ∨ c=b)
    (skip : ∀ w, f (a::a::w)=f w)
    (early : ∀ w, f (b::w)=f [b])
    (late : ∀ w, f (a::b::w)=f [a,b]) :
    Reg (fun w => f w=true) := by
  have g := Reg.alt (guard_reg (f []) (.atom []))
    (.alt (guard_reg (f [a]) (.atom [a]))
      (.alt (guard_reg (f [b]) (.cat (.atom [b]) everything))
        (guard_reg (f [a,b]) (.cat (.atom [a,b]) everything))))
  refine (Reg.cat (.star (.atom [a,a])) g).of_iff ?_
  intro w
  constructor
  · intro h
    induction w using twoStep with
    | nil => exact ⟨_,_,.nil,.inl ⟨h,rfl⟩,rfl⟩
    | singleton c =>
      rcases split c with rfl|rfl
      · exact ⟨_,_,.nil,.inr (.inl ⟨h,rfl⟩),rfl⟩
      · exact ⟨_,_,.nil,.inr (.inr (.inl ⟨h,_,[],rfl,trivial,rfl⟩)),rfl⟩
    | cons c d w ih =>
      rcases split c with rfl|rfl
      · rcases split d with rfl|rfl
        · rw [skip] at h
          obtain ⟨u,v,t,q,rfl⟩ := ih h
          exact ⟨_,v,Star.cons rfl t,q,rfl⟩
        · rw [late] at h
          exact ⟨_,_,.nil,.inr (.inr (.inr ⟨h,_,w,rfl,trivial,rfl⟩)),rfl⟩
      · rw [early] at h
        exact ⟨_,_,.nil,.inr (.inr (.inl ⟨h,_,d::w,rfl,trivial,rfl⟩)),rfl⟩
  · rintro ⟨u,v,t,q,rfl⟩
    have e : f (u++v)=f v := by
      induction t with
      | nil => rfl
      | cons h _ ih => cases h; rw [List.append_assoc]; exact (skip _).trans ih
    rw [e]
    rcases q with ⟨h,rfl⟩|⟨h,rfl⟩|⟨h,_,v,rfl,_,rfl⟩|⟨h,_,v,rfl,_,rfl⟩
    · exact h
    · exact h
    · exact (early v).trans h
    · exact (late v).trans h

theorem key_shift (k n j) (l : j<2) : key (k+1) (2*n+j)=2*key k n+j := by
  obtain ⟨r,t,e,a⟩ : ∃ r t,r<2^k ∧ n=r+2^k*t :=
    ⟨_,_,Nat.mod_lt n (Nat.two_pow_pos k),(Nat.mod_add_div n (2^k)).symm⟩
  have b : 2*r+j<2^(k+1) := by rw [Nat.pow_succ]; omega
  rw [a,show 2*(r+2^k*t)+j=2*r+j+2^(k+1)*t by rw [Nat.pow_succ',Nat.mul_assoc]; omega,
    key_of b,key_of e,Nat.pow_succ',Nat.mul_assoc]; omega

theorem mate_shift (k) (p : 0<n) (l : j<2) :
    mate (k+1) (2*n-j)=2*mate k n+j := by
  obtain ⟨i,m,e,t⟩ := broad k n
  have h : 2*n-j+(2*m+j)=2^(k+1+i) := by
    rw [show k+1+i=k+i+1 by omega,Nat.pow_succ]; omega
  rw [paired (by omega) h (by rw [Nat.pow_succ]; omega),key_shift _ _ _ l,paired p e t]

theorem tail_four (n) : tail (4*n)=tail n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [show 4*(n+1)=2*(2*(n+1)) by omega,tail_double (by omega),tail_double (by omega)]
    have := tail_range (n+1); omega

theorem key_zero (n) : key 0 n=tail n := by simp [key,Nat.mod_one]
theorem mate_zero (p : 0<n) : mate 0 n=tail n := by
  simp [mate,Nat.sub_add_cancel p]

theorem key_reg (f : Nat → Bool) (k) :
    Reg (fun w => f (key k (V w))=true) := by
  induction k generalizing f with
  | zero =>
    apply base_reg (fun w => f (key 0 (V w))) O I bit
    · intro w
      simp only [key_zero,lowO,show 2*(2*V w)=4*V w by omega,tail_four]
    · intro w
      simp only [key_zero,lowI,tail_odd]
    · intro w
      simp only [key_zero,lowO,lowI,tail_double (Nat.succ_pos _),tail_odd]
  | succ k ih =>
    apply branches (fun w => f (key (k+1) (V w)))
    · apply (ih (fun t => f (2*t))).of_iff
      intro w
      rw [lowO,←Nat.add_zero (2*V w),key_shift _ _ _ (by decide),Nat.add_zero]
    · apply (ih (fun t => f (2*t+1))).of_iff
      intro w; rw [lowI,key_shift _ _ _ (by decide)]

theorem mate_reg (f : Nat → Bool) (k) :
    Reg (fun w => f (mate k (c w))=true) := by
  induction k generalizing f with
  | zero =>
    apply base_reg (fun w => f (mate 0 (c w))) I O (fun a => (bit a).symm)
    · intro w
      rw [mate_zero (pos _),mate_zero (pos _),ci,ci,show 2*(2*c w)=4*c w by omega,tail_four]
    · intro w
      have := pos w
      rw [mate_zero (pos _),mate_zero (pos _),co,co,ce,
        show 2*c w-1=2*(c w-1)+1 by omega,tail_odd]
      exact congrArg f (show 1=tail (2*1-1) by decide +kernel)
    · intro w
      have := pos w
      rw [mate_zero (pos _),mate_zero (pos _),ci,ci,co,co,ce,
        show 2*c w-1=2*(c w-1)+1 by omega,tail_double (Nat.succ_pos _),tail_odd]
      exact congrArg f (show 3-1=tail (2*(2*1-1)) by decide +kernel)
  | succ k ih =>
    apply branches (fun w => f (mate (k+1) (c w)))
    · apply (ih (fun t => f (2*t+1))).of_iff
      intro w; rw [co,mate_shift _ (pos _) (by decide)]
    · apply (ih (fun t => f (2*t))).of_iff
      intro w
      rw [ci,←Nat.sub_zero (2*c w),mate_shift _ (pos _) (by decide),Nat.add_zero]

theorem regular_B (l : d<2^(k+1)) :
    Reg (fun w => Bounded (V w) d) :=
  (key_reg (fun m => go (k+1) d (2^(k+1)+27) m) (k+1)).of_iff
    (fun _ => (runB_iff l).symm)

theorem regular_A (l : d<2^(k+1)) :
    Reg (fun w => SmallA (c w) d) :=
  (mate_reg (fun m => go (k+1) d (2^(k+1)+27) m) (k+1)).of_iff
    (fun _ => (runA_iff (pos _) l).symm)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Window
