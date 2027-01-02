import Decidability.M4N2.Gliders.T19M7.Programs.TriBufferRead

/-!
# Resolving up to two units of growth per negative call

Append a single zero trit. The negative trace now either determines
the exact positive outcome or produces a shorter description of all
remaining work in M7's binary language.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Buffer

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
open Travel
variable {d u' : Nat}
variable {f₀ g₀ : Engine.Pair} {l₀ : Nat}

def trim : W → W
 | e => e
 | o e => e
 | o x => o (trim x)
 | i x => i (trim x)
 | t x => t (trim x)

def trimResult : Tri.Result → Tri.Result
 | hit => hit
 | exit x => exit (trim x)
 | nextW x => nextW (trim x)

theorem trim0 (x) : trim (cat x (o e))=x := by
  induction x with
  | e => rfl
  | o x ih =>
    have d : cat x (o e) ≠ e := by
      intro h
      have := width_cat x (o e)
      rw [h,width,width,width] at this; omega
    rw [cat,trim,ih]; exact d
  | i | t => simp only [cat,trim, *]

theorem trim_data (v) : trimResult (add v (o e))=v := by
  cases v <;> simp only [add,trimResult,trim0]

def extract (g : Engine.Pair) (d : Nat) : Reply :=
  match g with
  | (go v,_) => if d=0 then .value (trimResult v) else .value (add v (Short.pad (d-1)))
  | (callT _,s) => atCall (d-1) s

def shorten (f : Engine.Pair) := extract (evaluate (load f 0)) (loss (load f 0))

theorem lifted_data (p : Trace e f (go v,[])) (n) :
    evaluate (load f n) =
      (go (add v (asc e (total f - total (go v,[])) (pad n))),[]) := by
  obtain ⟨k,l,q⟩ := p.lift
  rw [show total f-total (go v,[])=k by omega]
  exact final_eq (q e (pad n)) (.data _)

theorem nil_pad (v : Tri.Result) : add v (Short.pad 0)=v := by
  cases v <;> simp only [Short.pad,asc,add,cat_e]

theorem from_data (p : Trace e f (go v,[])) (r : v≠hit) :
    equivalent f (shorten f) := by
  obtain ⟨k,l,_⟩ := p.lift
  have b := weight (f:=f) (mt (untouched p).mp (by simp [r])) 0
  have h := data_add p l
  unfold shorten loss
  rw [lifted_data p,b,show total f-total (go v,[])=k by omega]
  have z : ∀ a, total (go (add v a),[])=total (go v,[])+width a :=
    fun a => grow_weight (f:=(go v,[])) (by simp [r]) a
  cases k with
  | zero =>
    rw [asc,z,size,show total f+0+2-(total (go v,[])+(0+2))=0 by omega,extract,
        if_pos rfl,show pad 0=o e by rfl,trim_data]
    rwa [nil_pad] at h
  | succ k =>
    rw [asc_first,z,Band.size,show total f+0+2-(total (go v,[])+(k+2))=1 by omega,
      extract,if_neg (by decide : (1:Nat)≠0),nil_pad]
    rwa [tail_plus] at h

theorem extract_step (g : Engine.Pair) (d) : extract g (d+1) = read g d := by
  obtain ⟨c,w⟩ := g
  cases c <;> simp only [extract,read,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]

theorem from_record (p : Record f (k+1) s) :
    shorten f=compile (site k s) := by
  obtain ⟨t,a⟩ := evaluate_result (site k s)
  have g := final_eq (p.first.join t) a
  obtain ⟨_,u,_⟩ := t.lift
  have b := p.receipt.2
  have c := weight p.clean 0
  have l : loss (load f 0) = loss (site k s)+1 := by rw [loss,loss,g]; omega
  rw [shorten,g,l,extract_step]; rfl

theorem at_zero (p : Record f 0 s) : shorten f=.value hit := by
  have t := p.move e (pad 0)
  rw [asc] at t
  have a : Trace e (load f 0) (callT e,O::O::s) := t.last (.zero _ _)
  have d := (at_end a (.empty _)).mp p.zero.at_cost
  rw [shorten,loss,final_eq a (.empty _),d,Nat.sub_self]; rfl

theorem shorten_ok (f) : equivalent f (shorten f) := by
  obtain ⟨g,t,h⟩ := negative f
  cases h with
  | empty s =>
    obtain ⟨k,d,_⟩ := t.lift
    have p : Record f k s := ⟨t,d⟩
    cases k with
    | zero => rw [at_zero p]; exact positive_zero p
    | succ k =>
      rw [from_record p]
      exact from_trace p.receipt.1 (compile_ok _)
  | hit w =>
    have p := (untouched t).mpr rfl
    obtain ⟨c,q⟩ := f
    cases p
    rw [shorten,loss,show load (go hit,q) 0=(go hit,q) by rfl,final_eq (.same _) (.hit _),Nat.sub_self]
    exact hit_go rfl
  | data v =>
    cases v with
    | hit =>
      have p := (untouched t).mpr rfl
      obtain ⟨c,q⟩ := f
      cases p
      rw [shorten,loss,show load (go hit,q) 0=(go hit,q) by rfl,final_eq (.same _) (.hit _),Nat.sub_self]
      exact hit_go rfl
    | nextW | exit => exact from_data t (by simp)

theorem deep_program (p : Record (load f 0) (2*j+3) s) :
    equivalent f (.defer (wrap j s)) := by
  have h := shorten_ok f
  have b := p.2
  rw [shorten,loss,final_eq p.1 (.empty _),show total (load f 0)-total (callT e,s)=
      2*j+3 by omega,extract,atCall,if_neg (by omega),show (2*j+3-1)/2-1=j by omega] at h
  exact h

theorem deep_live (p : Record (load f 0) (2*j+3) s) :
    Blank f ↔ Lap.LiveAt (Double.Seven.start (wrap j s)) := by
  rw [(deep_program p).blank]
  exact ⟨fun h => Lap.Blank.live h,fun h => h.blank⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Buffer
