import Decidability.M4N2.Gliders.T19M7.Programs.TriTimerOne

/-!
# A single unary family of programs for bounded M7 halting
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Timer

open Double Double.Seven Lap
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B

variable {w v u : Word}
local notation "M" => Double.Seven.start

def mark (second : Bool) (w : Word) : Bool :=
  match Control.runLength I w with
  | none => false
  | some (k,_) => k%2 == 0 || (second && k == 1)

theorem none_ones (k) :
    Control.runLength I (put I k [])=none ∧ mask (put I k [])=0 := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [put,Control.runLength,if_pos rfl,ih.1,mi,Double.Seven.start,ih.2]
    exact ⟨rfl,rfl⟩

theorem leading_E (k w) : E (mask (put I (2*k) (O::w))) := by
  induction k with
  | zero =>
    rw [Nat.mul_zero,put,mo]
    exact .odd _
  | succ k ih =>
    rw [Nat.mul_succ,put,put,mi,Double.Seven.start,mi,Double.Seven.start,←Nat.mul_assoc]
    exact ih.four

theorem leading_one (k w) :
    mask (put I k (O::w))%4=2 ↔ k=1 := by
  match k with
  | 0 => rw [put,mo,Double.Seven.start]; constructor <;> omega
  | 1 =>
    change mask (I::O::w)%4=2 ↔ _
    rw [mi,Double.Seven.start,mo,Double.Seven.start]; constructor <;> omega
  | _+2 =>
    rw [put,put,mi,Double.Seven.start,mi,Double.Seven.start]; constructor <;> omega

theorem mark_ok (w : Word) (f : Bool) :
    mark f w=true ↔ E (mask w) ∨ (f=true ∧ mask w%4=2) := by
  rw [mark]
  rcases leading w with ⟨k,rfl⟩|⟨k,u,rfl⟩
  · rw [(none_ones _).1,(none_ones _).2]
    have h : ¬ E 0 := fun p => Nat.lt_irrefl _ p.pos
    simp [h]
  · rw [Space.read_all (by decide : I≠O)]
    have t : E (mask (put I k (O::u))) ↔ k%2=0 := by
      rcases natCases k with ⟨i,rfl⟩|⟨i,rfl⟩
      · exact iff_of_true (leading_E _ _) (by omega)
      · rw [put,mi,Double.Seven.start]
        exact iff_of_false (leading_E _ _).noDouble (by omega)
    simp [t,leading_one]

theorem guard (w) : mark false w=true ↔ F (M w)%2=1 := by
  rw [mark_ok,←twice,Double.Seven.start,←Nat.mul_assoc]
  simp only [Bool.false_eq_true,false_and,or_false,show 2*2=4 by rfl]
  exact ⟨E.four,E.inv⟩

theorem flag_read (w) : mark true w=true ↔ Flag (mask w) := by
  simp [mark_ok,Flag]

def query (k : Nat) (w : Word) := put I (2*k+1) (O::O::I::w)

def alarm (w : Word) : Bool :=
  match Space.probe w 0 with
  | some (_::v) => mark true v
  | _ => false

def check (k : Nat) (w : Word) : Bool :=
  mark false w || alarm (query k w)

theorem query_eq (k w) : query k w=prefixAt (2*k+2)++w := by
  rw [(form k).1,Control.put_append]; rfl

theorem response_zero (j w) :
    response (j+2) (M w)=0 ↔ Space.probe (prefixAt (j+2)++w) 0=none := by
  rw [←no_return,←input,arithmetic]; constructor <;> omega

theorem alarm_ok (k w) :
    alarm (query k w)=true ↔ Flag (response (2*k+2) (M w)) := by
  rw [query_eq,alarm]
  cases h : Space.probe (prefixAt (2*k+2)++w) 0 with
  | none =>
    rw [(response_zero _ _).mpr h]
    exact iff_of_false (by decide) (by rintro (p|b); exact Nat.lt_irrefl _ p.pos; contradiction)
  | some v =>
    obtain ⟨u,rfl,d⟩ := first h
    rw [test_eq] at d
    rw [d]
    exact flag_read _

theorem check_ok (k w) : check k w=true ↔ HaltsBy (2*k+3) w := by
  rw [check,Bool.or_eq_true,guard,alarm_ok,one_all (by omega : (2*k+2)%2=0),
    ←signal_iff,signal,test_eq,test_eq]
  rfl

theorem check_physical (w) :
    Utmost.HaltsFrom Sister.M 0 (Sister.input w) ↔ ∃ k, check k w=true := by
  rw [physical]
  constructor
  · rintro ⟨j,g⟩
    obtain ⟨i,v,u,l,p,t⟩ := (signal_iff _ _).mp g
    exact ⟨j,(check_ok _ _).mpr ⟨i,v,u,by omega,p,t⟩⟩
  · rintro ⟨k,g⟩
    exact ⟨_,(signal_iff _ _).mpr ((check_ok _ _).mp g)⟩

theorem clear (g : check k w=false) :
    ¬ signal (2*k+3) w ∧ ¬signal (2*k+2) w := by
  have t : ¬signal (2*k+3) w := by
    rw [signal_iff,←check_ok,g]; decide
  refine ⟨t,fun p => t ?_⟩
  rw [signal,test_eq,test_eq] at p ⊢
  exact Red.next p

theorem sweep_out (g : check k w=false) (h : Space.probe (query k w) 0=none) :
    ∃ j, j≤2*k+2 ∧ Budget.Sweeps w j := by
  rw [query_eq,←response_zero] at h
  exact off (clear g).2 (by rw [test_eq,h])

theorem progress (g : check k w=false) (h : Space.probe (query k w) 0=some v) :
    ∃ u, March (2*k+3) w u ∧ v=I::I::I::u ∧ ¬HaltsBy (2*k+3) w := by
  have f := (clear g).2
  rw [signal,←ten_iff (2*k),←ten_iff (2*k+1)] at f
  rw [query_eq] at h
  obtain ⟨u,t,a⟩ := resume f h
  exact ⟨_,t,a,fun b => (clear g).1 ((signal_iff _ _).mpr b)⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Timer
