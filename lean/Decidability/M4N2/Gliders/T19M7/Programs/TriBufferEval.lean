import Decidability.M4N2.Gliders.T19M7.Programs.TriBufferOne

/-!
# Executable negative endpoint, returning the final pending bits
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Buffer

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
open Travel
variable {d u' : Nat}
variable {f₀ g₀ : Engine.Pair} {l₀ : Nat}

def terminal : Engine.Pair → Bool
 | (callT e,_) | (go _,[]) | (go hit,_) => true
 | _ => false

theorem terminal_ok (f) : terminal f=true ↔ End f := by
  constructor
  · obtain ⟨c,w⟩ := f
    cases c with
    | callT x => cases x <;> first | exact fun _ => .empty _ | intro h; contradiction
    | go r =>
      cases w with
      | nil => exact fun _ => .data _
      | cons => cases r <;> first | exact fun _ => .hit _ | intro h; contradiction
  · intro p
    cases p with
    | data | empty => rfl
    | hit w => cases w <;> rfl

abbrev Going (g f : Engine.Pair) := Hop e f g

theorem access (p : Ends e f) : Acc Going f := by
  obtain ⟨g,t,a⟩ := p
  induction t with
  | same => exact Acc.intro _ (fun _ q => (a.no q).elim)
  | more m _ ih =>
    refine .intro _ (fun _ q => ?_)
    cases m.det q
    exact ih a

def finish (f : Engine.Pair) (p : Acc Going f) : {g // Trace e f g ∧ End g} :=
  @Acc.rec _ Going (fun c _ => {g // Trace e c g ∧ End g})
    (fun c _ rec => if a : terminal c=true then ⟨c,.same _,(terminal_ok c).mp a⟩ else
      have u : Hop e c (Engine.step e c) := by
        rcases upright e c with t|⟨g,t⟩
        · exact (a ((terminal_ok _).mpr t)).elim
        rw [t.step]; exact t
      let g := rec _ u
      ⟨g.val,.more u g.property.1,g.property.2⟩) f p

def evaluate (f : Engine.Pair) := (finish f (access (negative f))).val

theorem evaluate_result (f) : Trace e f (evaluate f) ∧ End (evaluate f) :=
  (finish f (access (negative f))).property

theorem final_eq (a : Trace e f g) (p : End g) : evaluate f=g :=
  End.join (evaluate_result _).1 a (evaluate_result _).2 p

def loss (f : Engine.Pair) := total f - total (evaluate f)

def empty_call : Engine.Pair → Bool
 | (callT e,_) => true
 | _ => false

theorem empty_iff (g) : empty_call g=true ↔ ∃ w, g=(callT e,w) := by
  constructor
  · obtain ⟨c,w⟩ := g
    cases c with
    | go => intro h; contradiction
    | callT x =>
      cases x <;> first | exact fun _ => ⟨_,rfl⟩ | intro h; contradiction
  · rintro ⟨_,rfl⟩; rfl

theorem record_iff (f) (k) : (∃ s, Record f k s) ↔
    empty_call (evaluate f)=true ∧ loss f=k := by
  constructor
  · rintro ⟨s,a,d⟩
    rw [loss,final_eq a (.empty _)]
    exact ⟨rfl,by omega⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨w,t⟩ := (empty_iff _).mp a
    have r := (evaluate_result f).1
    rw [t] at r
    obtain ⟨k,d,_⟩ := r.lift
    exact ⟨w,r,by rw [loss,t]; omega⟩

def good (f : Engine.Pair) (k : Nat) : Bool :=
  let g := load f (2*k)
  empty_call (evaluate g) && decide (3 ≤ loss g) && (loss g%2 == 1)

theorem good_ok (f k) : good f k=true ↔ Deep f (2*k) := by
  simp only [good,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Deep,record_iff]
  constructor
  · rintro ⟨⟨g,a⟩,b⟩
    exact ⟨(loss (load f (2*k))-3)/2,g,by omega⟩
  · rintro ⟨j,h,d⟩
    exact ⟨⟨h,by omega⟩,by omega⟩

theorem good_forever (f) : Blank f ↔ ∀ k, good f k=true := by
  simp only [good_ok,single_family]

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Buffer
