import Decidability.M4N2.Gliders.T19M7.Settlement.TriSettled
import Decidability.M4N2.Gliders.T19M7.Trits.TriOnline

/-!
# A finite stop derivation forces a terminal trit orbit

Use the explicit prefix identity on a successful inner call. Once
the trit state has a finite rejection, every data extension rejects
as well. The two base stops reach D and N(2), respectively.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Stack

open W Result Joint Suffix

variable {x y z : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {P Q : Nat → Prop} {S T : Prop} {d : Option Nat}

open Cross

def Dead : Tri.Result → Prop
 | hit => False
 | nextW _ => True
 | exit x => Settled x false

def Reject (x : W) (w : Word) := ∃ v, Start e x w v ∧ Dead v

theorem Dead.ne (h : Dead v) : v≠hit := by rintro rfl; exact h

theorem Dead.extend (h : Dead v) (z : W) : Dead (add v z) := by
  cases v with
  | hit => exact h
  | nextW => trivial
  | exit x => exact Settled.extend h z

theorem Dead.prev (p : Tick shift u v) (h : Dead v) : Dead u := by
  cases p with
  | stay => exact h
  | skip => trivial
  | @work x a f =>
    cases a with
    | hit => exact False.elim h
    | nextW => exact Settled.more f h
    | exit => exact Settled.no f

theorem Dead.back (p : Suffix.Run shift u (put O k []) v) (h : Dead v) : Dead u := by
  induction k generalizing u with
  | zero => rw [put] at p; cases p; exact h
  | succ k ih =>
    rw [put] at p
    obtain ⟨_,f,g⟩ := bitO.mp p
    exact Dead.prev f (ih g)

theorem Reject.extend (h : Reject e w) (x) : Reject x w := by
  obtain ⟨v,f,d⟩ := h
  obtain ⟨_,_,p⟩ := run_extend f d.ne
  exact ⟨_,p e x,d.extend _⟩

theorem Reject.unpad (p : Reject x (w++put O k [])) : Reject x w := by
  obtain ⟨v,f,d⟩ := p
  obtain ⟨u,t⟩ := run_total (exit x) w
  obtain ⟨z,g⟩ := run_total u (put O k [])
  cases (Travel.runsTogether t g).det f
  exact ⟨_,t,d.back g⟩

theorem Reject.enter {y : Word} (h : J w (some y)) (d : Reject x (put I k y)) :
    Reject (asc e k (i x)) w := by
  obtain ⟨v,p,t⟩ := d
  obtain ⟨j,l,_⟩ := Space.one h _ rfl
  have a : Start e (asc e k (i x)) (w++put O j []) v ↔ Residual e (asc e k (i x)) (y++[]) v := (Online.triple h l []).2
  have g : FitsP y := Online.fits h
  obtain ⟨r,s,rfl⟩ := g
  apply Reject.unpad (k:=j)
  refine ⟨v,?_,t⟩
  rw [a,List.append_nil,shape,←asc_add]
  rw [←put_add,lift_one] at p
  exact p

theorem Reject.last (r k) : Reject e (put I (2*r) (I :: put O k [])) := by
  refine ⟨nextW (asc e k (o (Block.zeros r e))),?_,trivial⟩
  rw [turns,Start,bitI,turn,ticks]; exact .nil _

theorem Reject.wall : Reject e (chunk 2 []) :=
  ⟨exit (t e),.one (.zero (.skip _) (.zero (.skip _) (.one (.nil _)))),Settled.trap _⟩

theorem Reject.inner (d : Reject e w) (r k) : Reject e (arg r k w) := by
  obtain ⟨_,a,b⟩ := d.extend (asc e k (Block.ones (r+1) e))
  exact ⟨_,(nest _ _ _).mpr a,b⟩

theorem Reject.outer {y : Word} (f : J w (some y))
    (p : Reject (Block.ones m e) (put I k y)) : Reject e (arg m k w) := by
  obtain ⟨v,g,t⟩ := Reject.enter f p
  exact ⟨_,(nest _ _ _).mpr g,t⟩

theorem reject (h : J w none) : Reject e w := by
  refine J.rec (motive_1:=fun w d _ => d=none → Reject e w)
    (motive_2:=fun n w d _ => ∀ j, n=j+1 → d=none → Reject (Block.ones j e) w)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h rfl
  · intro _; intro; contradiction
  · intro _ _; intro; contradiction
  · intro r k _; exact Reject.last r k
  · intro _; exact Reject.wall
  · intro _ r k _ ih _; exact Reject.inner (ih rfl) r k
  · intro _ _ z r k p _ _ ih d
    cases z with
    | none => exact Reject.outer p (ih _ rfl rfl)
    | some => contradiction
  · intro _ _ d; contradiction
  · intro _ n _ ih j _ _; exact (ih rfl).extend _
  · intro x y z n p _ _ ih j d f
    cases Nat.succ.inj d
    cases n with
    | zero =>
      rename_i a
      cases a; contradiction
    | succ n => exact Reject.enter (k:=0) p (ih _ rfl f)

theorem stop_iff (p : Suffix.Run shift (exit e) w v) : J w none ↔ Dead v := by
  constructor
  · intro h
    obtain ⟨_,a,t⟩ := reject h
    cases p.det a; exact t
  · intro d
    have t : Den False True v 1 := by
      cases v with
      | hit => exact d
      | nextW => exact stopped.mpr trivial
      | exit x => exact (Settled.sound d).mpr trivial
    rcases (on_program p).mpr t with ⟨a,_⟩|⟨_,_,f⟩
    · obtain ⟨z,g,q⟩ := (Double.scan _).mp a
      cases z with
      | none => exact g
      | some => contradiction
    · contradiction

def Good : Tri.Result → Prop
 | hit => True
 | nextW _ => False
 | exit x => Settled x true

theorem Good.prev (p : Tick shift u v) (h : Good v) : Good u := by
  cases p with
  | stay => exact h
  | skip => exact False.elim h
  | @work x a f =>
    cases a with
    | hit => exact Settled.yes f
    | nextW => exact Settled.more f h
    | exit => exact False.elim h

theorem Good.back (p : Suffix.Run shift u (put O k []) hit) : Good u := by
  induction k generalizing u with
  | zero => rw [put] at p; cases p; trivial
  | succ k ih =>
    rw [put] at p
    obtain ⟨_,f,g⟩ := bitO.mp p
    exact Good.prev f (ih g)

theorem return_iff (p : Suffix.Run shift (exit e) w v) : Live.Success w ↔ Good v := by
  constructor
  · rintro ⟨y,h⟩
    have d := (Online.cap w y.length).mpr ⟨y,h,by omega⟩
    obtain ⟨z,l⟩ := run_total v (put O y.length [])
    cases (Travel.runsTogether p l).det d
    exact Good.back l
  · intro d
    have t : Den True False v 1 := by
      cases v with
      | hit => trivial
      | nextW => exact False.elim d
      | exit x => exact (Settled.sound d).mpr trivial
    rcases (on_program p).mpr t with ⟨_,f⟩|⟨_,a,_⟩
    · contradiction
    · exact (Double.returns _).mp ⟨_,a⟩

theorem can_run (p : Suffix.Run shift (exit e) w (exit x)) :
    (∃ t, J w t) ↔ ∃ b, Settled x b := by
  constructor
  · rintro ⟨_|y,h⟩
    · exact ⟨false,(stop_iff p).mp h⟩
    · exact ⟨true,(return_iff p).mp ⟨_,h⟩⟩
  · rintro ⟨_|_,h⟩
    · exact ⟨_,(stop_iff p).mpr h⟩
    · obtain ⟨_,a⟩ := (return_iff p).mpr h
      exact ⟨_,a⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Stack
