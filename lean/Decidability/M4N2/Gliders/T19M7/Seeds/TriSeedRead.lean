import Decidability.M4N2.Gliders.T19M7.Seeds.TriSeedCode

/-!
# Reading a T19 computation from the first return of M7
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Seed

open Double Double.Seven Lap
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B

open W Suffix
variable {x y : W} {w u : Word}

theorem run (d : Closed n) (x) :
    (∃ b, Eval (pack x n) b) ↔ ∃ a, Eval n a ∧ Stack.Stack True False x a := by
  induction x generalizing n with
  | e => simp only [pack,Stack.Stack,and_true]
  | o x ih =>
    rw [pack,ih ((show 2*(2*n+1)+1=4*n+3 by omega) ▸ d.odd.odd)]
    constructor
    · rintro ⟨b,t,g⟩
      obtain ⟨a,u,r⟩ := out_zero.mp t
      refine ⟨_,u,?_⟩
      rw [Stack.Stack]
      unfold ZeroAction at r
      split <;> rename_i f
      · rw [if_pos f] at r
        obtain ⟨_,h,rfl⟩ := r
        exact .inr ⟨_,h,g⟩
      · rw [if_neg f] at r
        rwa [← r]
    · rintro ⟨a,h,g⟩
      rw [Stack.Stack] at g
      split at g <;> rename_i f
      · rcases g with ⟨_,t⟩|⟨m,r,u⟩
        · contradiction
        exact ⟨_,out_zero.mpr ⟨_,h,by rw [ZeroAction,if_pos f]; exact ⟨_,r,rfl⟩⟩,u⟩
      · exact ⟨_,out_zero.mpr ⟨_,h,by rw [ZeroAction,if_neg f]⟩,g⟩
  | i x ih =>
    rw [pack,ih d.four]
    constructor
    · rintro ⟨_,t,g⟩
      obtain ⟨_,h,r⟩ := (out_one d).mp t
      exact ⟨_,h,.inr ⟨_,r,g⟩⟩
    · rintro ⟨_,h,⟨_,t⟩|⟨_,r,g⟩⟩
      · contradiction
      exact ⟨_,(out_one d).mpr ⟨_,h,r⟩,g⟩
  | t x ih =>
    rw [pack,ih ((show 2*(4*n)+1=8*n+1 by omega) ▸ d.four.odd)]
    constructor
    · rintro ⟨_,t,g⟩
      obtain ⟨_,h,r⟩ := (out_two d).mp t
      exact ⟨_,h,.inr ⟨_,r,g⟩⟩
    · rintro ⟨_,h,⟨_,t⟩|⟨_,r,g⟩⟩
      · contradiction
      exact ⟨_,(out_two d).mpr ⟨_,h,r⟩,g⟩

theorem accepted (h : Stack.Stack True False x 5) : Accept x := by
  have t := (Stack.data_five _).mpr h
  obtain ⟨w,p,l⟩ := Stack.header x
  have a : Stack.Den True False (.exit x) 1 := t
  have g : Live.Success w := by
    rcases (Stack.on_program p).mpr a with ⟨_,f⟩|⟨_,b,_⟩
    · contradiction
    exact (Double.returns _).mp ⟨_,b⟩
  have u : Stack.Settled x true := (Stack.return_iff p).mp g
  clear h t p a g l
  generalize eq : true=b at u
  induction u with
  | yes d => exact .done d
  | no | trap => contradiction
  | more d _ ih => exact .step d (ih eq)

theorem read_accept (h : OpenTop (code x) p s) : Accept x := by
  obtain ⟨_,a,t,g,_⟩ := unfour (Closed.one.pack x) h
  obtain ⟨_,u,v⟩ := (run .one x).mp ⟨a,_,_,t,g⟩
  cases initial.unique u
  exact accepted v

theorem history (h : Online.History x w) : Eval (pack x 1) (Double.c w) := by
  induction h with
  | root => exact initial
  | @push x s g ih =>
    rw [Online.last,pack_cat,pack,pack,out_zero]
    refine ⟨_,ih,?_⟩
    have := Double.pos s
    rw [Double.co,Double.co,Double.co,ZeroAction,if_neg (by omega : (2*c s-1)%2≠0)]
    rw [Double.co]
    omega
  | @run x y w s d m g t a ih =>
    have u : Gives (2*Double.c w) (Double.c s) := Double.forward a
    cases t with
    | zero =>
      rw [Online.last,pack_cat,pack,pack,out_zero,put,put,Double.ci]
      refine ⟨_,ih,?_⟩
      rw [Double.ci,ZeroAction,if_pos (by omega : 2*Double.c w%2=0)]
      exact ⟨_,u,rfl⟩
    | one =>
      rw [Online.last,pack_cat,pack,pack,out_one (Closed.one.pack x),put]
      exact ⟨_,ih,u⟩
    | marker =>
      rw [Online.last,pack_cat,pack,pack,out_two (Closed.one.pack x),put]
      rw [Double.ci,← Nat.mul_assoc] at u
      exact ⟨_,ih,u⟩

theorem encoded (h : Online.History x w) :
    OpenTop (code x) (width x%2) (2*Double.c w) := by
  obtain ⟨p,g⟩ := (history h).top (Closed.one.pack x)
  exact (phase x _ _ g) ▸ g

theorem exact_read (h : OpenTop (code x) p s) :
    p=width x%2 ∧ ∃ w, Online.History x w ∧ s=2*Double.c w := by
  obtain ⟨w,g⟩ := Online.complete (read_accept h)
  obtain ⟨a,b⟩ := h.unique (encoded g)
  exact ⟨a,w,g,b⟩

theorem read (l : code x<2^k) :
    0<F (code x+2^k) ↔ k%2=width x%2 ∧
      ∃ w, Online.History x w ∧ Double.c w<2^k := by
  constructor
  · intro h
    obtain ⟨s,t,u⟩ := bridge l (closed x).off h
    obtain ⟨b,w,g,rfl⟩ := exact_read t
    rw [Nat.pow_succ] at u
    exact ⟨b,_,g,by omega⟩
  · rintro ⟨a,_,h,u⟩
    exact ((encoded h).positive l a (by rw [Nat.pow_succ]; omega)).1

theorem answer (h : Online.History x w) (l : code x<2^k)
    (b : k%2=width x%2) :
    F (code x+2^k)=2*(2^k-Double.c w) := by
  by_cases a : Double.c w<2^k
  · have t := ((encoded h).positive l b (by rw [Nat.pow_succ]; omega)).2
    rw [Nat.pow_succ] at t
    omega
  · have z : ¬ 0<F (code x+2^k) := fun j => by
      have t := ((encoded h).iff l).mp j |>.2
      rw [Nat.pow_succ] at t
      omega
    omega

def Possible (n : Nat) := ∃ k, n<2^k ∧ 0<F (n+2^k)

theorem possible (d : F n=0) :
    Possible n ↔ ∃ p s, OpenTop n p s := by
  constructor
  · rintro ⟨_,l,h⟩
    obtain ⟨_,t,_⟩ := bridge l d h
    exact ⟨_,_,t⟩
  · rintro ⟨p,s,h⟩
    let j := 2*(s+n)+p
    have l : n<2^j := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by decide : 0<2) (by unfold j; omega))
    have f : s<2^(j+1) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by decide : 0<2) (by unfold j; omega))
    exact ⟨_,l,(h.positive l (by have := h.bit; unfold j; omega) f).1⟩

theorem accepts (x) : Possible (code x) ↔ Accept x := by
  rw [possible (closed x).off]
  constructor
  · rintro ⟨_,_,t⟩; exact read_accept t
  · intro a
    obtain ⟨_,h⟩ := Online.complete a
    exact ⟨_,_,encoded h⟩

def Oracle (test : Nat → Bool) := ∀ n, F n=0 → (test n=true ↔ Possible n)

theorem oracle {test} (p : Oracle test) : Tri.Oracle (fun x => test (code x)) :=
  fun x => (p _ (closed x).off).trans (accepts x)

theorem decided {test} (p : Oracle test) :
    Utmost.MachineDecidedBy Live.T19Machine (Live.decider (Neg.checks (orbit_test (oracle p)))) :=
  Tri.decided (oracle p)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Seed
