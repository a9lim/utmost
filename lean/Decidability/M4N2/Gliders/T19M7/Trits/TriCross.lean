import Decidability.M4N2.Gliders.T19M7.Trits.TriRow

/-!
# An exact transposition of P, including the returned word

If P(w) = 1^k 00 s, start the trit interpreter with arbitrary data x.
Running w from N(x) is exactly calling H(q^k x) and then running s.
Equivalently each leading 1 trit pays for a full P on the program.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Cross

open Utmost W Result Joint Suffix Control

variable {b x u : W} {v r t' : Tri.Result} {q : W → W}
variable {w y z s : Word} {k n j : Nat}

def Start (b x : W) (w : Word) (v : Tri.Result) :=
  Suffix.Run (jump b) (exit x) w v

def Finish (b x : W) (w : Word) (v : Tri.Result) :=
  ∃ r, EvalT (jump b) x r ∧ Suffix.Run (jump b) r w v

theorem bitO : Suffix.Run q v (O :: w) r ↔ ∃ z, Tick q v z ∧ Suffix.Run q z w r := by
  constructor
  · intro h
    cases h with
    | zero a g => exact ⟨_,a,g⟩
  · rintro ⟨_,a,g⟩; exact .zero a g

theorem bitI : Suffix.Run q v (I :: w) r ↔ Suffix.Run q (turn v) w r := by
  constructor
  · intro h
    cases h with
    | one g => exact g
  · exact .one

theorem onD : Suffix.Run q (nextW x) (O :: w) r ↔ Suffix.Run q (nextW (q x)) w r := by
  constructor
  · intro h
    obtain ⟨_,a,g⟩ := bitO.mp h
    cases a
    exact g
  · exact .zero (.skip _)

theorem onN : Start b x (O :: w) v ↔ Finish b x (I :: w) v := by
  constructor
  · intro h
    obtain ⟨_,a,g⟩ := bitO.mp h
    cases a with
    | work p => exact ⟨_,p,.one g⟩
  · rintro ⟨_,p,h⟩
    exact .zero (.work p) (bitI.mp h)

theorem one : Finish b (i x) w v ↔ Finish b x (I :: O :: w) v := by
  constructor
  · rintro ⟨_,p,h⟩
    cases p with
    | oneEnd g => exact ⟨_,g,.one (.zero .stay h)⟩
    | oneMore g f => exact ⟨_,g,.one (.zero (.work f) h)⟩
    | oneExit g => exact ⟨_,g,.one (.zero (.skip _) h)⟩
  · rintro ⟨r,p,h⟩
    obtain ⟨_,a,g⟩ := bitO.mp (bitI.mp h)
    cases r with
    | hit => cases a; exact ⟨_,.oneEnd p,g⟩
    | nextW u =>
      cases a with
      | work f => exact ⟨_,.oneMore p f,g⟩
    | exit u => cases a; exact ⟨_,.oneExit p,g⟩

theorem two : Start b x (O :: O :: w) v ↔ Finish b (i x) w v :=
  onN.trans one.symm

theorem zero : Finish b (o x) w v ↔ Finish b x (O :: O :: w) v := by
  constructor
  · rintro ⟨_,p,h⟩
    cases p with
    | zeroEnd g => exact ⟨_,g,.zero .stay (.zero .stay h)⟩
    | zeroMore g => exact ⟨_,g,.zero (.skip _) (.zero (.skip _) h)⟩
    | zeroExit g f => exact ⟨_,g,two.mpr ⟨_,f,h⟩⟩
  · rintro ⟨r,p,h⟩
    cases r with
    | hit =>
      obtain ⟨_,a,g⟩ := bitO.mp h
      cases a
      obtain ⟨_,a,g⟩ := bitO.mp g
      cases a
      exact ⟨_,.zeroEnd p,g⟩
    | nextW u =>
      exact ⟨_,.zeroMore p,onD.mp (onD.mp h)⟩
    | exit u =>
      obtain ⟨_,a,g⟩ := two.mp h
      exact ⟨_,.zeroExit p a,g⟩

theorem turns (n : Nat) :
    Start b x (put I (2*n) w) v ↔ Start b (Block.zeros n x) w v := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,put_add,ih,put,put,put,Start,bitI,bitI]
    rfl

theorem turn_odd (n : Nat) :
    Start b x (put I (2*n+1) w) v ↔
      Suffix.Run (jump b) (nextW (Block.zeros (n+1) x)) w v := by
  rw [put,← put_end,turns,Start,bitI]
  rfl

theorem ticks (n : Nat) :
    Suffix.Run (jump b) (nextW x) (put O n w) v ↔
      Suffix.Run (jump b) (nextW (asc b n x)) w v := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => rw [put,← put_end,ih,onD,asc]

theorem zeros (n : Nat) :
    Finish b (Block.zeros n x) w v ↔ Finish b x (put O (2*n) w) v := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [Block.zeros,zero,ih,Nat.mul_succ,put_add]
    rfl

theorem marker :
    Finish b (t x) w v ↔ Suffix.Run (jump b) (nextW (t (jump b x))) w v := by
  constructor
  · rintro ⟨_,h,g⟩; cases h; exact g
  · exact fun g => ⟨_,.marker _,g⟩

theorem lift_one (k : Nat) (w : Word) :
    Start b x (put I k (O :: O :: w)) v ↔ Finish b (asc b k (i x)) w v := by
  rcases natCases k with ⟨n,rfl⟩|⟨n,rfl⟩
  · rw [turns,two,Block.even_on_i]
  · rw [turn_odd,onD,onD,asc,Block.even_on_i,jump,marker,Block.early,Block.early]
    rfl

theorem base (n : Nat) (w : Word) :
    Start b x (put I (2*n) (O :: w)) v ↔
      Finish b x (put O (2*n) (I :: w)) v := by
  rw [turns,onN,zeros]

theorem nest (r s : Nat) (w : Word) :
    Start b x (arg r s w) v ↔
      Start b (asc b s (Block.ones (r+1) (jump b x))) w v := by
  rw [Power.Program.arg_form,turn_odd,onD,Block.early,ticks,bitI]
  rfl

def Residual (b x : W) (w : Word) (v : Tri.Result) :=
  ∃ k s, w = put I k (O :: O :: s) ∧ Finish b (asc b k x) s v

theorem shape {k : Nat} {s : Word} : Residual b x (put I k (O :: O :: s)) v ↔
    Finish b (asc b k x) s v := by
  constructor
  · rintro ⟨j,w,e,h⟩
    have d := congrArg (runLength I) e
    rw [Space.read_all (show I ≠ O by decide),Space.read_all (show I ≠ O by decide)] at d
    cases d
    exact h
  · exact fun h => ⟨_,_,rfl,h⟩

def FitsP (w : Word) := ∃ k s, w = put I k (O :: O :: s)

def Action (w y : Word) :=
  FitsP y ∧ ∀ {b x v}, Start b x w v ↔ Residual b x y v

theorem front (d : FitsP y) (n : Nat) :
    Residual b x (put I n y) v ↔ Residual b (asc b n x) y v := by
  obtain ⟨k,s,rfl⟩ := d
  rw [← put_add,shape,shape,asc_add]

theorem same (d : FitsP y) :
    Residual b (i x) y v ↔ Start b x y v := by
  obtain ⟨k,s,rfl⟩ := d
  rw [shape,lift_one]

theorem Action.pass (h : Action w y) :
    Start b (i x) w v ↔ Start b x y v := h.2.trans (same h.1)

theorem Action.iter (a : ∀ {w y}, prefixJ n w = some y → Action w y)
    (d : FitsP w) (g : repeatCall (prefixJ n) k w = some z) :
    FitsP z ∧ ∀ {b x v}, Residual b (Block.ones k x) w v ↔ Residual b x z v := by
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
      intro b x v
      rw [Block.ones,same d,(a p).2,t]

theorem first (n : Nat) (w : Word) : Action (put I (2*n) (O :: w)) (even n w) := by
  refine ⟨⟨0,put O (2*n) (I :: w),rfl⟩,?_⟩
  intro b x v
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
  · intro b x v
    rw [nest,t.2,← front t.1,f]
    exact (front (b := b) (x := x) d 1).symm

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

theorem move (p : Space.probe w 0 = some y) :
    Start b (i x) w v ↔ Start b x y v := (action p).pass

theorem remainder (p : Space.probe w 0 = some (put I k (O :: O :: s))) :
    Start b x w v ↔ Finish b (asc b k x) s v :=
  (action p).2.trans shape

theorem hit_iff :
    Start b x w hit ↔ Joint.Program (jump b) (exit x) w := by
  constructor
  · intro h; exact (Suffix.Run.hit_iff h).mpr rfl
  · suffices ∀ {u}, Joint.Program (jump b) u w → Suffix.Run (jump b) u w hit from
      fun g => this g
    intro u p
    induction p with
    | done => exact .nil _
    | tick t _ ih => exact .zero t ih
    | swap _ ih => exact .one ih

theorem need (h : Start b x w hit) : ∃ y, Space.probe w 0 = some y := by
  rw [Joint.exact_prefix,put,List.append_nil]
  obtain ⟨v,p⟩ := run_total (exit e) w
  apply p.hit_iff.mpr
  cases v with
  | hit => rfl
  | nextW _ | exit _ =>
    obtain ⟨_,_,a⟩ := run_extend p (by simp)
    cases (a b x).det h

theorem step :
    Start b (i x) w hit ↔ ∃ y, Space.probe w 0 = some y ∧ Start b x y hit := by
  constructor
  · intro h
    obtain ⟨y,p⟩ := need h
    exact ⟨_,p,(move p).mp h⟩
  · rintro ⟨_,p,h⟩; exact (move p).mpr h

def explicit (w : Word) := Space.probe w 0

theorem transfer (n : Nat) :
    Start b (Block.ones n x) w hit ↔
      ∃ y, repeatCall explicit n w = some y ∧ Start b x y hit := by
  induction n generalizing w with
  | zero =>
    exact ⟨fun h => ⟨_,rfl,h⟩,by rintro ⟨_,e,g⟩; cases e; exact g⟩
  | succ n ih =>
    rw [Block.ones,step,repeatCall]
    constructor
    · rintro ⟨u,p,h⟩
      obtain ⟨y,t,g⟩ := ih.mp h
      rw [show explicit w = some u from p]
      exact ⟨y,t,g⟩
    · rintro ⟨y,t,g⟩
      cases p : explicit w with
      | none => rw [p] at t; contradiction
      | some u =>
        rw [p,Option.bind_some] at t
        exact ⟨_,p,ih.mpr ⟨y,t,g⟩⟩

def Spend (x : W) (w : Word) (k : Nat) := Start e x (w ++ put O k []) hit

theorem first_blank (x : W) (w : Word) (k : Nat) :
    Spend (i x) w k ↔ ∃ y j, J w (some y) ∧
      y.length = w.length+2+j ∧ j ≤ k ∧ Spend x y (k-j) := by
  rw [Spend,step]
  have e (y : Word) :
      Space.probe (w ++ put O k []) 0 = some y ↔ Space.probe w k = some y := by
    simp [Space.probe,put,length_put]
  constructor
  · rintro ⟨y,p,h⟩
    obtain ⟨z,j,a,d,c,rfl⟩ := (Space.calibrated _ _ _).mp ((e y).mp p)
    exact ⟨_,_,a,d,c,h⟩
  · rintro ⟨y,j,p,d,c,g⟩
    exact ⟨_,(e _).mpr (Space.padded p d c),g⟩

theorem cost (t : Many n w (some y)) : w.length+2*n ≤ y.length := by
  induction n generalizing w with
  | zero => cases t; omega
  | succ n ih =>
    cases t with
    | cons p t =>
      obtain ⟨_,d,_⟩ := Space.one p _ rfl
      have := ih t
      omega

theorem sum (n : Nat) :
    Spend (Block.ones n x) w k ↔ ∃ y j, Many n w (some y) ∧
      y.length = w.length+2*n+j ∧ j ≤ k ∧ Spend x y (k-j) := by
  induction n generalizing w k with
  | zero =>
    constructor
    · intro p; exact ⟨_,0,.nil _,rfl,Nat.zero_le _,p⟩
    · rintro ⟨_,j,h,a,_,g⟩
      cases h
      rw [show j = 0 by omega] at g
      exact g
  | succ n ih =>
    rw [Block.ones,first_blank]
    constructor
    · rintro ⟨u,i,p,d,h,f⟩
      obtain ⟨y,j,g,a,c,m⟩ := ih.mp f
      refine ⟨y,i+j,.cons p g,by omega,by omega,?_⟩
      rw [← Nat.sub_sub]; exact m
    · rintro ⟨y,j,h,d,l,g⟩
      cases h with
      | cons p t =>
        obtain ⟨i,a,_⟩ := Space.one p _ rfl
        have b : i ≤ j := by
          have := cost t
          omega
        refine ⟨_,i,p,a,by omega,ih.mpr ⟨_,j-i,t,by omega,by omega,?_⟩⟩
        rw [show k-i-(j-i)=k-j by omega]
        exact g

theorem single (x : W) (w : Word) (k : Nat) :
    Spend x w k ↔ path (read (number (exit x)) w) k = 0 := by
  rw [Spend,hit_iff]
  change Joint.Program shift _ _ ↔ _
  rw [Joint.minus,read_append,Joint.blanks]
  rfl

theorem code (x : W) :
    ∃ c, ∀ w k, Spend x w k ↔
      ∃ y, J (c ++ w) (some y) ∧ y.length ≤ (c ++ w).length+2+k := by
  refine ⟨encode (Tiles.Golden.B (value x)+1),?_⟩
  intro w k
  have p := Tiles.Golden.ltB (value x)
  rw [Joint.at_most,single,read_append,encode_ok _ (by omega)]
  rfl

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Cross
