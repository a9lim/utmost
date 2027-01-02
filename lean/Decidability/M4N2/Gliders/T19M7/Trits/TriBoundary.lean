import Decidability.M4N2.Gliders.T19M7.Trits.TriMachine

/-!
# Recover P exactly by stopping just before H reaches the empty word

The first empty call records the remaining program s. A successful
P(w) then equals 1^(length(w)-length(s)) 00 s. The statement includes
the whole pending continuation, with no supplied right blanks.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Boundary

open Utmost W Result Joint Suffix Control Engine Engine.State

inductive Observe : Pair → Word → Prop where
 | endAt (w : Word) : Observe (callT e,w) w
 | before {c : Pair} {s : Word} : Observe (Engine.step e c) s → Observe c s

variable {x a : W} {u : Tri.Result} {w s y z l p : Word}
  {c d f : Pair} {m n j k : Nat}

theorem dead (w : Word) (h : Observe (go hit,w) s) : False := by
  generalize he : (go hit,w) = c at h
  induction h generalizing w with
  | endAt => cases he
  | @before c s h ih =>
    subst c
    cases w with
    | nil => exact ih [] rfl
    | cons j w =>
      rcases bit j with rfl|rfl <;> exact ih w rfl

theorem advance (h : c.1 ≠ callT e) : Observe c s ↔ Observe (Engine.step e c) s := by
  constructor
  · intro p
    cases p with
    | endAt => exact False.elim (h rfl)
    | before h => exact h
  · exact .before

theorem unique (h : Observe c s) (g : Observe c y) : s = y := by
  induction h generalizing y with
  | endAt w =>
    cases g with
    | endAt => rfl
    | before h => exact (dead _ h).elim
  | before h ih =>
    cases g with
    | endAt => exact (dead _ h).elim
    | before g => exact ih g

def Start (x : W) (w s : Word) := Observe (go (exit x),w) s
def Finish (x : W) (w s : Word) := Observe (callT x,w) s
def OnD (x : W) (w s : Word) := Observe (go (nextW x),w) s

theorem bitI : Start x (I :: w) s ↔ OnD (o x) w s :=
  advance (c := (go (exit x),_)) (by simp)

theorem oneD : OnD x (I :: w) s ↔ Start x w s :=
  advance (c := (go (nextW x),_)) (by simp)

theorem onD : OnD x (O :: w) s ↔ OnD (shift x) w s :=
  advance (c := (go (nextW x),_)) (by simp)

theorem onN : Start x (O :: w) s ↔ Finish x (I :: w) s :=
  advance (c := (go (exit x),_)) (by simp)

theorem one : Finish (i x) w s ↔ Finish x (I :: O :: w) s :=
  advance (c := (callT (i x),_)) (by simp)

theorem two : Start x (O :: O :: w) s ↔ Finish (i x) w s :=
  onN.trans one.symm

theorem zero : Finish (o x) w s ↔ Finish x (O :: O :: w) s :=
  advance (c := (callT (o x),_)) (by simp)

theorem marker : Finish (t x) w s ↔ OnD (t (shift x)) w s :=
  advance (c := (callT (t x),_)) (by simp)

theorem turns (n : Nat) :
    Start x (put I (2*n) w) s ↔ Start (Block.zeros n x) w s := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,put_add,ih,put,put,put,bitI,oneD]
    rfl

theorem turn_odd (n : Nat) :
    Start x (put I (2*n+1) w) s ↔ OnD (Block.zeros (n+1) x) w s := by
  rw [put,← put_end,turns,bitI]
  rfl

theorem ticks (n : Nat) :
    OnD x (put O n w) s ↔ OnD (asc e n x) w s := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => rw [put,← put_end,ih,onD,asc]

theorem zeros (n : Nat) :
    Finish (Block.zeros n x) w s ↔ Finish x (put O (2*n) w) s := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [Block.zeros,zero,ih,Nat.mul_succ,put_add]
    rfl

theorem lift_one (k : Nat) (w : Word) :
    Start x (put I k (O :: O :: w)) s ↔ Finish (asc e k (i x)) w s := by
  rcases natCases k with ⟨n,rfl⟩|⟨n,rfl⟩
  · rw [turns,two,Block.even_on_i]
  · rw [turn_odd,onD,onD,asc,Block.even_on_i,jump,marker]
    unfold shift
    rw [ Block.early,Block.early]
    rfl

theorem base (n : Nat) (w : Word) :
    Start x (put I (2*n) (O :: w)) s ↔
      Finish x (put O (2*n) (I :: w)) s := by
  rw [turns,onN,zeros]

theorem nest (r j : Nat) (w : Word) :
    Start x (arg r j w) s ↔
      Start (asc e j (Block.ones (r+1) (shift x))) w s := by
  rw [Power.Program.arg_form,turn_odd,onD,ticks,oneD]
  unfold shift
  rw [Block.early]

variable {v : Word}

def Residual (x : W) (w v : Word) :=
  ∃ k s, w = put I k (O :: O :: s) ∧ Finish (asc e k x) s v

theorem shape {k : Nat} {s : Word} : Residual x (put I k (O :: O :: s)) v ↔
    Finish (asc e k x) s v := by
  constructor
  · rintro ⟨j,w,e,h⟩
    have d := congrArg (runLength I) e
    rw [Space.read_all (show I ≠ O by decide),Space.read_all (show I ≠ O by decide)] at d
    cases d
    exact h
  · exact fun h => ⟨_,_,rfl,h⟩

def FitsP (w : Word) := ∃ k s, w = put I k (O :: O :: s)

def Action (w y : Word) :=
  FitsP y ∧ ∀ {x v}, Start x w v ↔ Residual x y v

theorem front (d : FitsP y) (n : Nat) :
    Residual x (put I n y) v ↔ Residual (asc e n x) y v := by
  obtain ⟨k,s,rfl⟩ := d
  rw [← put_add,shape,shape,asc_add]

theorem same (d : FitsP y) :
    Residual (i x) y v ↔ Start x y v := by
  obtain ⟨k,s,rfl⟩ := d
  rw [shape,lift_one]

theorem Action.pass (h : Action w y) :
    Start (i x) w v ↔ Start x y v := h.2.trans (same h.1)

theorem Action.iter (a : ∀ {w y}, prefixJ n w = some y → Action w y)
    (d : FitsP w) (g : repeatCall (prefixJ n) k w = some z) :
    FitsP z ∧ ∀ {x v}, Residual (Block.ones k x) w v ↔ Residual x z v := by
  induction k generalizing w with
  | zero =>
    cases g
    exact ⟨d,Iff.rfl⟩
  | succ k ih =>
    rw [repeatCall] at g
    cases p : prefixJ n w with
    | none => rw [p] at g; contradiction
    | some y =>
      rw [p,Option.bind_some] at g
      obtain ⟨e,t⟩ := ih (a p).1 g
      refine ⟨e,?_⟩
      intro x v
      rw [Block.ones,same d,(a p).2,t]

theorem first (n : Nat) (w : Word) : Action (put I (2*n) (O :: w)) (even n w) := by
  refine ⟨⟨0,put O (2*n) (I :: w),rfl⟩,?_⟩
  intro x v
  exact (base _ _).trans (shape (k := 0)).symm

theorem apply_arg (a : ∀ {w y}, prefixJ n w = some y → Action w y)
    (p : prefixJ n w = some y) (h : repeatCall (prefixJ n) (k+1) (put I j y) = some z) :
    Action (arg k j w) (I :: z) := by
  have t := a p
  have g : FitsP (put I j y) := by
    obtain ⟨l,s,rfl⟩ := t.1
    exact ⟨j+l,s,(put_add _ _ _ _).symm⟩
  obtain ⟨d,f⟩ := Action.iter a g h
  refine ⟨?_,?_⟩
  · obtain ⟨l,s,rfl⟩ := d
    exact ⟨l+1,s,rfl⟩
  · intro x v
    rw [nest,t.2,← front t.1,f]
    exact (front (x := x) d 1).symm

theorem act (p : prefixJ n w = some y) : Action w y := by
  induction n generalizing w y with
  | zero => contradiction
  | succ n ih =>
    rcases leading w with ⟨i,rfl⟩|⟨i,t,rfl⟩
    · rw [prefixJ,Sister.allzero] at p
      contradiction
    rcases natCases i with ⟨r,rfl⟩|⟨r,rfl⟩
    · rw [Space.even_run] at p
      cases p
      exact first _ _
    rcases Scan.split t with ⟨s,rfl⟩ | ⟨s,v,rfl⟩
    · rw [prefixJ,Space.read_all (show I ≠ O by decide)] at p
      simp only [Option.bind_eq_bind,Option.bind_some,show (2*r+1)%2 ≠ 0 by omega,if_false,
        Sister.zero_run] at p
      contradiction
    rw [← Power.Program.arg_form] at p ⊢
    obtain ⟨_,_,a,h,rfl⟩ := Sister.unroll _ _ _ _ _ p
    exact apply_arg ih a h

theorem action (p : Space.probe w 0 = some y) : Action w y := by
  rw [Space.probe,put,List.append_nil] at p
  exact act p

theorem reaches (g : Observe c s) : Meaning e c.1 c.2 hit := by
  induction g with
  | endAt w => exact ⟨_,.endWord,stopped _ _⟩
  | @before c s h ih =>
    have p := Engine.correct e c [] hit
    simp only [List.append_nil] at p
    exact p.mpr ih

theorem see (p : Space.probe w 0 = some (put I k (O :: O :: s))) : Start e w s := by
  have g := ((action p).2 (x := e) (v := s)).trans shape
  rw [asc_empty] at g
  exact g.mpr (.endAt _)

theorem precise (g : Start e w s) :
    Space.probe w 0 = some (put I (w.length-s.length) (O :: O :: s)) := by
  obtain ⟨y,h⟩ := Cross.need (b := e) (x := e) (reaches g)
  obtain ⟨k,z,rfl⟩ := (action h).1
  cases unique g (see h)
  rw [h]
  rw [Space.probe,put,List.append_nil] at h
  have f := Space.prefix_cost _ h
  simp only [length_put,List.length_cons] at f
  rw [show w.length-s.length = k by omega]

theorem iff_start (w s : Word) :
    Start e w s ↔ Space.probe w 0 = some (put I (w.length-s.length) (O :: O :: s)) :=
  ⟨precise, see⟩

/-- A directed computation usable with any appended program. -/
def To (c d : Pair) : Prop :=
  ∀ p y, Observe (d.1,d.2 ++ p) y → Observe (c.1,c.2 ++ p) y

theorem single (c : Pair) : To c (Engine.step e c) := by
  intro p y h
  rcases c with ⟨s,w⟩
  cases s with
  | callT x => cases x <;> exact .before h
  | go r =>
    cases w with
    | nil => exact h
    | cons j w =>
      rcases bit j with rfl|rfl <;> cases r <;> exact .before h

theorem To.chain (g : To c d) (h : To d f) : To c f :=
  fun p y a => g p y (h p y a)

theorem To.append {a f : State} (h : To (a,w) (f,z)) (p : Word) :
    To (a,w ++ p) (f,z ++ p) := by
  intro u y
  simp only [List.append_assoc]
  exact h _ _

theorem calcTo (n : Nat) (g : steps e n c = d) : To c d := by
  subst d
  induction n generalizing c with
  | zero => exact fun _ _ h => h
  | succ n ih => exact (single c).chain (ih (c := Engine.step e c))

theorem To.run (h : To c d) : Observe d y → Observe c y := by
  have g := h [] y
  rw [List.append_nil,List.append_nil] at g
  exact g

theorem To.join {a b d : State} (g : To (a,w) (b,[])) (h : To (b,p) (d,s)) :
    To (a,w ++ p) (d,s) := (g.append p).chain h

theorem result (g : To (go (exit e),w) (callT e,s)) :
    Space.probe w 0 = some (put I (w.length-s.length) (O :: O :: s)) :=
  precise (g.run (.endAt _))

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Boundary
