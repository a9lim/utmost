import Decidability.M4N2.Gliders.T19M7.Cycles.TriTravel

/-!
# Recover a dependency path from the running interpreter

The residual program encodes all active frames. When the machine
enters another trit call its word length equals the total edge cost.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Travel

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
open Dependency

inductive Spine (a : W) : W → Word → Prop where
 | top : Spine a a []
 | firstO {x : W} {w : Word} : Spine a (o x) w → Spine a x (O :: O :: w)
 | firstI {x : W} {w : Word} : Spine a (i x) w → Spine a x (I :: O :: w)
 | restO {x y : W} {w : Word} :
    Spine a (o x) w → PCall x (exit y) → Spine a (i y) w
 | restI {x y : W} {w : Word} :
    Spine a (i x) w → PCall x (nextW y) → Spine a y (I :: w)

theorem Spine.path (p : Spine a x w) : Path a w.length x := by
  induction p with
  | top => exact .same _
  | firstO _ ih => exact ih.trans (.step (.zero _) (.same _))
  | firstI _ ih => exact ih.trans (.step (.one _) (.same _))
  | restO _ g ih => exact ih.trans (.step (.laterO g) (.same _))
  | restI _ g ih => exact ih.trans (.step (.laterI g) (.same _))

inductive Valid (a : W) : Engine.Pair → Prop where
 | call {x : W} {w : Word} : Spine a x w → Valid a (callT x,w)
 | done {x : W} {w : Word} {v : Tri.Result} :
    Spine a x w → PCall x v → Valid a (go v,w)
 | before0 {x y : W} {w : Word} :
    Spine a (o x) w → PCall x (nextW y) → Valid a (go (nextW (push y)),O :: w)
 | before1 {x y : W} {w : Word} :
    Spine a (i x) w → PCall x (nextW y) → Valid a (go (exit y),O :: w)
 | beforeN {x y : W} {w : Word} :
    Spine a (i x) w → PCall x (exit y) → Valid a (go (nextW (o y)),O :: w)

theorem Spine.next (d : Spine a x w) (g : PCall x v)
    (t : Hop (i e) (go v,w) f) : Valid a f := by
  induction d generalizing v f with
  | top => cases t
  | firstO u =>
    cases t with
    | tickD => exact .before0 u g
    | tickN => exact .call (.firstI (.restO u g))
  | firstI u =>
    cases t with
    | turnD => exact .before1 u g
    | turnN => exact .beforeN u g
  | restO u p ih => exact ih (.zeroExit p g) t
  | restI u p =>
    cases t with
    | turnD | turnN => exact .done u (.oneMore p g)

theorem Valid.next (d : Valid a f) (p : Hop (i e) f g) : Valid a g := by
  cases d with
  | call r =>
    cases p with
    | zero => exact .call (.firstO r)
    | one => exact .call (.firstI r)
    | marker => exact .done r (.marker _)
  | done r h => exact r.next h p
  | before0 r h =>
    cases p with
    | tickD => exact .done r (.zeroMore h)
  | before1 r h =>
    cases p with
    | tickN => exact .call (.restI r h)
  | beforeN r h =>
    cases p with
    | tickD => exact .done r (.oneExit h)

theorem Valid.trans (d : Valid a f) (t : Trace (i e) f g) : Valid a g := by
  induction t with
  | same => exact d
  | more p _ ih => exact ih (d.next p)

theorem Trace.spine (t : Trace (i e) (callT x,[]) (callT y,w)) : Spine x y w := by
  have p := Valid.trans (.call .top) t
  cases p with
  | call d => exact d

theorem Trace.path (t : Trace (i e) (callT x,[]) (callT y,w)) : Path x w.length y :=
  t.spine.path

theorem hasOne (t : Spins x) : checkOne x = true :=
  (checkOne_iff _).mpr t.path

theorem zero_iff (y : W) : Spins (o y) ↔ Path (o y) 1 (o y) := by
  constructor
  · intro p; exact p.path
  · intro p
    obtain ⟨_,d,g⟩ := (viaZero _).mp p
    exact spinZero g d

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Travel
