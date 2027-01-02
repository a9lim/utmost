import Decidability.M4N2.Gliders.T19M7.Settlement.TriCPS

/-!
# Arithmetic semantics of the T19 trit interpreter

An H call on trits x with residual argument n is the arithmetic
stack x applied to 4n−3. A D result invokes A(n) before running
the stack, an N result invokes A(2n). All equivalences permit a
certified stop as well as a number, with independent truth values.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Stack

open W Result Joint Suffix

variable {x y z : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {P Q : Nat → Prop} {S T : Prop} {d : Option Nat}

open Double

def Den (T S : Prop) : Tri.Result → Nat → Prop
 | hit, _ => T
 | nextW x, n => Data T S x n
 | exit x, n => Data T S x (2*n)

theorem data_base (p : 0<n) :
    Data T S x (2*(2*n-1)) ↔ Stack T S x (4*(2*n)-3) := by
  rw [Data,base (E.odd' p),show 4*(2*n-1)+1=4*(2*n)-3 by omega]

theorem data_turn (v : Tri.Result) (p : 0<n) :
    Den T S v (2*n) ↔ Den T S (turn v) n := by
  cases v with
  | hit | nextW => rfl
  | exit x =>
    change Data T S x (2*(2*n)) ↔ Data T S (o x) n
    rw [show 2*(2*n)=4*n by omega,data_zero p]

theorem mark (p : 0<n) : Stack T S (t x) (4*n-3) ↔ Data T S (t (shift x)) n := by
  have g : 4*n-3 = 2*(2*n-1)-1 := by omega
  rw [Stack,g,four (E.odd' (by omega)),odd (n:=2*n-1) (by omega),odd p]
  apply Invoke.congr
  intro v a
  change Invoke (2*(2*v)) (fun r => Stack T S x (2*r)) S ↔ Stack T S (t (shift x)) v
  rw [show 2*(2*v)=4*v by omega,Stack]
  exact Invoke.congr (by intro m h; exact carry _ _ (by have := grows h; omega))

theorem stack_zero (p : 0<n) :
    Stack T S (o x) (4*n-3) ↔ Stack T S x (4*(4*n-3)-3) := by
  rw [Stack,if_neg (by omega : (4*n-3)%2≠0)]

theorem stack_one (p : 0<n) :
    Stack T S (i x) (4*n-3) ↔ Stack T S x (4*(2*(2*n-1))-3) := by
  have g : 4*n-3 = 2*(2*n-1)-1 := by omega
  rw [Stack,g,base (E.odd' (by omega)),show 4*(2*(2*n-1)-1)+1=4*(2*(2*n-1))-3 by omega]

theorem h_sem (f : H x v) (p : 0<n) :
    Stack T S x (4*n-3) ↔ Den T S v n := by
  induction f generalizing n with
  | endWord => rfl
  | marker => exact mark p
  | zeroEnd _ ih =>
    rw [stack_zero p,ih (by omega)]
    rfl
  | zeroMore _ ih =>
    rw [stack_zero p,ih (by omega),Den,
      show 4*n-3=2*(2*n-1)-1 by omega,data_odd (by omega),data_odd p]
    rfl
  | @zeroExit x z v f g ih ih' =>
    rw [stack_zero p,ih (by omega),Den,
      show 4*n-3=2*(2*n-1)-1 by omega,data_base (by omega)]
    exact (stack_one p).symm.trans (ih' p)
  | oneEnd _ ih =>
    rw [stack_one p,ih (by omega)]
    rfl
  | @oneMore x y v f g ih ih' =>
    rw [stack_one p,ih (by omega),Den,data_base p,ih' (by omega),data_turn _ p]
  | oneExit _ ih =>
    rw [stack_one p,ih (by omega),Den,Den,show 2*(2*(2*n-1))=4*(2*n-1) by omega,
      ← data_zero (by omega),data_odd p]
    rfl

theorem tick_sem (f : Tick shift u v) (p : 0<n) :
    Den T S u (2*n-1) ↔ Den T S v n := by
  cases f with
  | stay => rfl
  | skip => exact data_odd p
  | work g => exact (data_base p).trans ((h_sem g (by omega : 0<2*n)).trans (data_turn _ p))

theorem run_sem (f : Suffix.Run shift u w v) :
    Den T S u (Double.c w) ↔ Den T S v 1 := by
  induction f with
  | nil => rfl
  | zero t _ ih => rw [co,tick_sem t (Double.pos _)]; exact ih
  | one _ ih => rw [ci,data_turn _ (Double.pos _)]; exact ih

theorem on_program (f : Suffix.Run shift (exit e) w v) :
    ((Double.A (2*Double.c w) none ∧ S) ∨ ∃ m, Gives (2*Double.c w) m ∧ T) ↔
      Den T S v 1 := run_sem f

theorem on_number (f : Suffix.Run shift (nextW e) w v) :
    ((Double.A (Double.c w) none ∧ S) ∨ ∃ m, Gives (Double.c w) m ∧ T) ↔
      Den T S v 1 := run_sem f

theorem step (h : H x v) : Den T S (exit x) 1 ↔ Den T S v 2 :=
  (data_five _).trans (h_sem h (by decide : 0<2))

theorem cont (h : H x (nextW y)) : Den T S (exit x) 1 ↔ Den T S (exit y) 1 :=
  step h

theorem success (h : H x hit) : Den T S (exit x) 1 ↔ T := step h

theorem failure (h : H x (exit y)) : Den T S (exit x) 1 ↔ S :=
  (step h).trans ((data_zero (by decide : 0<1)).symm.trans (data_one (o y)))

theorem trap (x : W) : Den T S (exit (t x)) 1 ↔ S := data_wall _

theorem stopped : Den T S (nextW x) 1 ↔ S := data_one _

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Stack
