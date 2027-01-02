import Decidability.M4N2.Gliders.T19M7.Programs.TriTimerBit

/-!
# Recovering the unrestricted M7 outcome from a family of very short M7 runs
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Timer

open Double Double.Seven Lap
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B

variable {w v u : Word}
local notation "M" => Double.Seven.start

local notation "Hit" => Double.Seven.Hits

def trial (k : Nat) (w : Word) := M (query k w)

theorem trial_eq (k w) : trial k w=4^(k+1)*(4*M w+3) := by
  rw [trial,query_eq,←input]
  induction k with
  | zero => exact tail2 _
  | succ k ih =>
    rw [Nat.mul_succ,next_input,ih,Nat.pow_succ 4 (k+1),Nat.mul_comm (4^(k+1)) 4,Nat.mul_assoc]

theorem trial_one (k w) :
    F (trial k w)=2*response (2*k+2) (M w) := by
  rw [trial,query_eq,←input,arithmetic]

theorem trial_two (k w) :
    F (F (trial k w))=response (2*k+4) (M w) := by
  rw [trial_one]; rfl

theorem trial_signal (k w) :
    HaltAt 1 (trial k w) ↔ response (2*k+4) (M w)%2=1 := by
  constructor
  · intro h
    rw [← trial_two]; exact h.last
  · intro h
    exact ⟨fun i d => by
      obtain rfl : i=0 := by omega
      rw [nth,trial_one]; omega,by rw [←trial_two] at h; exact h⟩

theorem fire (h : HaltAt j (M w)) (p : 0<j) (l : j≤2*k+1) :
    HaltAt 1 (trial k w) := by
  rw [trial_signal]
  by_cases a : j=1
  · subst j; exact h.same (by omega) (by omega)
  exact h.both (by omega) (by omega)

theorem live_E (p : LiveAt n) (k) : E (nth k n) :=
  E_of_even (p.tail k).next (p.tail k 1).2

theorem forever (h : LiveAt (M w)) (k) :
    HaltAt 2 (trial k w) := by
  have t : F (F (trial k w))=2*nth (2*k+5) (M w) := by
    rw [trial_two,read (fun i _ => (h (i+1)).2)]
  constructor
  · intro i d
    match i with
    | 0 => rw [nth,trial_one]; omega
    | 1 => rw [nth,nth,t]; omega
    | _+2 => omega
  · change F (F (F (trial k w)))%2=1
    have e := live_E h (2*k+5)
    rw [t,Double.Seven.base e]
    have := e.pos; omega

theorem trial_hit (h : HaltAt 1 (trial k w)) : Hit (M w) := by
  obtain ⟨i,_,u⟩ := (red_iff (2*k+4) _).mp (.inl ((trial_signal _ _).mp h))
  exact ⟨i+1,u⟩

theorem finite (g : F (M w)%2=0) (h : Hit (M w)) :
    ∃ b, ∀ k, b≤k → HaltAt 1 (trial k w) := by
  obtain ⟨i,p⟩ := h
  cases i with
  | zero => rw [nth,Double.Seven.start] at p; exfalso; omega
  | succ i =>
    obtain ⟨j,_,hj⟩ := least_halt p
    have d : 0<j := by
      by_cases z : j=0
      · subst j; have a : F (M w)%2=1 := hj.last; omega
      omega
    exact ⟨j,fun _ l => fire hj d (by omega)⟩

theorem detection (w) :
    Hit (M w) ↔ mark false w=true ∨ ∃ k, HaltAt 1 (trial k w) := by
  rw [guard]
  constructor
  · intro h
    by_cases g : F (M w)%2=1
    · exact .inl g
    obtain ⟨b,t⟩ := finite (by omega) h
    exact .inr ⟨b,t b (Nat.le_refl _)⟩
  · rintro (g|⟨k,g⟩)
    · exact ⟨1,g⟩
    exact trial_hit g

theorem safe (g : ¬Hit n) (i) : nth i n%2=0 := by
  have t : nth i n%2≠1 := fun p => g ⟨i,p⟩
  omega

theorem sweep_safe (h : Budget.Sweeps w j) : ¬Hit (M w) := by
  induction h with
  | out t =>
    rintro ⟨i,p⟩
    cases i with
    | zero => rw [nth,Double.Seven.start] at p; omega
    | succ i => rw [nth,(no_return _).mpr t,zero_nth] at p; contradiction
  | next t _ ih =>
    rintro ⟨i,p⟩
    cases i with
    | zero => rw [nth,Double.Seven.start] at p; omega
    | succ i =>
      rw [nth,(returned t).1,mi] at p
      exact ih ⟨i,p⟩

theorem guard_off (g : mark false w=false) : F (M w)%2=0 := by
  have d : F (M w)%2≠1 := by rw [Ne,←guard,g]; decide
  omega

theorem swept (k w) : (∃ i, i≤2*k+2 ∧ Budget.Sweeps w i) ↔
    mark false w=false ∧ F (trial k w)=0 := by
  rw [trial_one,show ∀ x:Nat, 2*x=0 ↔ x=0 by intro x; constructor <;> omega]
  constructor
  · rintro ⟨i,l,p⟩
    have a := safe (sweep_safe p)
    have t : mark false w=false := by
      cases h : mark false w with
      | false => rfl
      | true => have := (guard _).mp h; have u : F (M w)%2=0 := a 1; omega
    refine ⟨t,?_⟩
    rw [read (fun b _ => a (b+1))]
    by_cases b : nth (2*k+2+1) (M w)=0
    · rw [b]
    have := positive_before (Nat.pos_of_ne_zero b) (by omega : i+1≤2*k+2+1)
    rw [always_sweep p] at this; omega
  · rintro ⟨h,r⟩
    obtain ⟨e,z⟩ := timed_out (guard_off h) (by omega) r
    exact sweep ((clear_iff _ _).mp e) z

theorem stalled (h : HaltAt 2 n) : F n≠0 ∧ ¬ HaltAt 1 n := by
  constructor
  · intro t
    have := h.last
    simp [nth,t] at this
  · intro t
    have a : F (F n)%2=1 := t.last
    have b : F (F n)%2=0 := h.before 1 (by decide)
    omega

theorem persists (g : mark false w=false)
    (h : ∀ b, ∃ k, b≤k ∧ F (trial k w)≠0 ∧ ¬HaltAt 1 (trial k w)) :
    LiveAt (M w) := by
  have hn : ¬Hit (M w) := by
    intro t
    obtain ⟨b,a⟩ := finite (guard_off g) t
    obtain ⟨k,l,_,r⟩ := h b
    exact r (a k l)
  have ss := safe hn
  intro i
  obtain ⟨k,l,z,_⟩ := h i
  rw [trial_one,read (fun b _ => ss (b+1))] at z
  exact ⟨positive_before (n:=M w) (j:=2*k+2+1) (by omega) (by omega),ss i⟩

theorem survival (w) :
    LiveAt (M w) ↔ mark false w=false ∧ ∀ k, HaltAt 2 (trial k w) := by
  constructor
  · intro h
    refine ⟨?_,forever h⟩
    cases t : mark false w with
    | false => rfl
    | true => have := (guard _).mp t; have a : F (M w)%2=0 := (h 1).2; omega
  · rintro ⟨g,p⟩
    exact persists g (fun b => ⟨b,Nat.le_refl _,stalled (p b)⟩)

theorem large (g : mark false w=false) :
    (Hit (M w) ↔ ∃ b, ∀ k, b≤k → HaltAt 1 (trial k w)) ∧
    ((∃ i, Budget.Sweeps w i) ↔ ∃ b, ∀ k, b≤k → F (trial k w)=0) ∧
    (LiveAt (M w) ↔ ∃ b, ∀ k, b≤k → HaltAt 2 (trial k w)) := by
  refine ⟨⟨finite (guard_off g),?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨b,p⟩
    exact trial_hit (p b (Nat.le_refl _))
  · rintro ⟨i,p⟩
    exact ⟨i,fun k l => ((swept k w).mp ⟨i,by omega,p⟩).2⟩
  · rintro ⟨b,p⟩
    obtain ⟨i,_,h⟩ := (swept b w).mpr ⟨g,p b (Nat.le_refl _)⟩
    exact ⟨_,h⟩
  · intro h
    exact ⟨0,fun k _ => forever h k⟩
  · rintro ⟨b,p⟩
    exact persists g (fun d => ⟨b+d,by omega,stalled (p _ (by omega))⟩)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Timer
