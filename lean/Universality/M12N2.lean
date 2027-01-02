import Universality.M7N3

/-!
# A moving program and a guarded parity queue on a binary tape

The first 0 under the head is part of the encoding. Each command adds
one cell at each end of the program and consumes one cell of data.
A sample is scheduled between two 1s, consuming the first of them.
The two possible appendants both contain one zero. Thus previous
samples contribute a known alternation to the parity being read.

`lift` composes a simulation through the guarded queue with the physical
machine. The packet compiler in `lean-upstream` supplies these simulations.
-/

namespace Utmost.M12N2

open List
open M7N3 (parity parity_append scan Queue neutral)

/-- Standard-format TM (12, 2): `1RC1RB_0RF0RA_1RE1RD_1RB1RC_0LK0RH_0RG0LK_---1LE_0RI1RH_0RJ1RI_0RL1RH_0LL1LK_0RA1LK` -/
def machine : Utmost.TM 12 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 0, 1 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .R ⟨5, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨0, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨4, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 4, 0 => .step ⟨0, by omega⟩ .L ⟨10, by omega⟩
  | 4, 1 => .step ⟨0, by omega⟩ .R ⟨7, by omega⟩
  | 5, 0 => .step ⟨0, by omega⟩ .R ⟨6, by omega⟩
  | 5, 1 => .step ⟨0, by omega⟩ .L ⟨10, by omega⟩
  | 6, 0 => .halt
  | 6, 1 => .step ⟨1, by omega⟩ .L ⟨4, by omega⟩
  | 7, 0 => .step ⟨0, by omega⟩ .R ⟨8, by omega⟩
  | 7, 1 => .step ⟨1, by omega⟩ .R ⟨7, by omega⟩
  | 8, 0 => .step ⟨0, by omega⟩ .R ⟨9, by omega⟩
  | 8, 1 => .step ⟨1, by omega⟩ .R ⟨8, by omega⟩
  | 9, 0 => .step ⟨0, by omega⟩ .R ⟨11, by omega⟩
  | 9, 1 => .step ⟨1, by omega⟩ .R ⟨7, by omega⟩
  | 10, 0 => .step ⟨0, by omega⟩ .L ⟨11, by omega⟩
  | 10, 1 => .step ⟨1, by omega⟩ .L ⟨10, by omega⟩
  | 11, 0 => .step ⟨0, by omega⟩ .R ⟨0, by omega⟩
  | 11, 1 => .step ⟨1, by omega⟩ .L ⟨10, by omega⟩
  | _, _ => .halt

/-- Logical true denotes a zero on the tape, the digit we count. -/
def token : Bool → List Bool
  | true => [true,false,false,false,false,false,false]
  | false => [true,false,false,false,false,false,false,false,false]

@[simp] theorem parity_token (b : Bool) : parity (token b) = true := by cases b <;> rfl

/-- At rest each zero has a one immediately after it. -/
inductive Good : List Bool → Prop
  | nil : Good []
  | one {w} : Good w → Good (false :: w)
  | pair {w} : Good w → Good (true :: false :: w)

theorem Good.append {u v} (h : Good u) (g : Good v) : Good (u ++ v) := by
  induction h with
  | nil => exact g
  | one _ ih => exact ih.one
  | pair _ ih => exact ih.pair

theorem Good.tail {b w} (h : Good (b :: w)) : Good w := by
  cases h with
  | one h => exact h
  | pair h => exact h.one

theorem good_token (b : Bool) : Good (token b) := by
  cases b <;> simp only [token] <;> repeat constructor

/-- An empty program is an absorbing error state. This lets a caller
certify safety by reaching a nonempty program or by proving halting.
Only a delete on an empty queue is a halt. -/
def next : Queue → Option Queue
  | (true :: _, []) => none
  | (true :: cs, _ :: w) => some (cs ++ [true], w)
  | (false :: cs, false :: false :: w) =>
    some (cs ++ [false], false :: w ++ token (parity w))
  | _ => some ([],[])

abbrev Cells := List (Fin 2)
abbrev left (q : Fin 12) (l r : Cells) : Config 12 2 := .running q (Tape.atL l r)
abbrev right (q : Fin 12) (l r : Cells) : Config 12 2 := .running q (Tape.atR l r)
def digit (b : Bool) : Fin 2 := if b then 0 else 1
def bits (w : List Bool) := w.map digit
def pairs (u : List Bool) : Cells := u.flatMap (fun x => [1,digit x])
def pad (p : Bool) : Cells := if p then [0] else []

def forward (p : Bool) : Fin 12 := if p then 1 else 2
def value (p : Bool) : Fin 12 := if p then 0 else 3
def dispatch (p : Bool) : Fin 12 := if p then 5 else 4

theorem marker (p : Bool) : machine.trans (forward p) 1 =
    .step (digit p) .R (value p) := by cases p <;> rfl

theorem read_value (p x : Bool) : machine.trans (value p) (digit x) =
    .step 1 .R (forward (p ^^ x)) := by cases p <;> cases x <;> rfl

theorem delimiter (p : Bool) : machine.trans (forward p) 0 =
    .step (digit p) .R (dispatch p) := by cases p <;> rfl

theorem pairs_cons (x : Bool) (u : List Bool) :
    pairs (x :: u) = 1 :: digit x :: pairs u := rfl

/-- The bit of each new pair goes on the old marker. The separator
receives the last bit. The first 1 was supplied by the initial turn. -/
theorem integrate (p : Bool) (u : List Bool) (l z : Cells) :
    Reaches machine (right (forward p) (1 :: l) (pairs u ++ 0 :: z))
      (right (dispatch (p ^^ parity u)) ((pairs (scan p u)).reverse ++ l) z) := by
  induction u generalizing p l with
  | nil =>
    rw [parity, Bool.xor_false]
    exact Reaches.atR_right machine (delimiter p) (1 :: l) z
  | cons x u ih =>
    simp only [scan,pairs_cons,cons_append,reverse_cons,append_assoc,parity,← Bool.xor_assoc]
    exact (Reaches.atR_right machine (marker p) (1 :: l) _).trans
      ((Reaches.atR_right machine (read_value p x) _ _).trans (ih _ _))

def count (p : Bool) : Fin 12 := if p then 8 else 7

/-- Returning across a double zero invokes the left turn again.
Each such turn adds two further ones. -/
private def tailRun (n : Nat) (l : Cells) :=
  left 11 l (0 :: replicate n 1 ++ [0])

theorem close_odd (l : Cells) :
    Reaches machine (right 8 l []) (tailRun 6 l) := by
  have a : Reaches machine (right 8 l []) (tailRun 2 (0 :: 0 :: l)) := ⟨9,rfl⟩
  have b : Reaches machine (tailRun 2 (0 :: 0 :: l)) (tailRun 4 (0 :: l)) := ⟨11,rfl⟩
  have c : Reaches machine (tailRun 4 (0 :: l)) (left 10 (0 :: l) (replicate 6 1 ++ [0])) :=
    ⟨14,rfl⟩
  exact ((a.trans b).trans c).trans (Reaches.atL_left machine
    (q := 10) (a := 0) (w := 0) (q' := 11) rfl l _)

theorem close (p t : Bool) (l : Cells) :
    Reaches machine (right (count p) l (pad t)) (left 11 l (bits (token p) ++ [0])) := by
  cases p with
  | true => cases t <;> exact close_odd l
  | false =>
    have a : Reaches machine (right 7 l (pad t)) (right 8 (0 :: l) []) := by
      cases t <;> exact ⟨1,rfl⟩
    have b : Reaches machine (tailRun 6 (0 :: l)) (left 10 (0 :: l) (replicate 8 1 ++ [0])) :=
      ⟨18,rfl⟩
    exact ((a.trans (close_odd _)).trans b).trans (Reaches.atL_left machine
      (q := 10) (a := 0) (w := 0) (q' := 11) rfl l _)

def back : List Bool → Fin 12
  | false :: _ => 10
  | _ => 11

theorem return_one (w : List Bool) : machine.trans (back w) 1 = .step 1 .L 10 := by
  cases w with
  | nil => rfl
  | cons b => cases b <;> rfl

theorem sample {w : List Bool} (h : Good w) (p t : Bool) (l : Cells) :
    Reaches machine (right (count p) l (bits w ++ pad t))
      (left (back w) l (bits (w ++ token (p ^^ parity w)) ++ [0])) := by
  induction h generalizing l p with
  | nil =>
    rw [parity,Bool.xor_false]
    exact close p t l
  | @one w h ih =>
    rw [parity,Bool.false_xor]
    have a : machine.trans (count p) 1 = .step 1 .R (count p) := by cases p <;> rfl
    exact (Reaches.atR_right machine a l _).trans ((ih p (1 :: l)).trans
      (Reaches.atL_left machine (return_one w) l _))
  | @pair w h ih =>
    rw [parity,parity,Bool.false_xor,← Bool.xor_assoc]
    have a : Reaches machine (right (count p) l (0 :: 1 :: (bits w ++ pad t)))
        (right (count (p ^^ true)) (1 :: 0 :: l) (bits w ++ pad t)) := by
      cases p <;> exact (Reaches.atR_right machine (q := _) (a := 0) (w := 0)
        (q' := _) rfl _ _).trans (Reaches.atR_right machine
        (a := 1) (w := 1) rfl _ _)
    exact (a.trans (ih _ _)).trans ((Reaches.atL_left machine (return_one w) (0 :: l) _).trans
      (Reaches.atL_left machine (q := 10) (a := 0) (w := 0) (q' := 11) rfl l _))

theorem rewind (p : Bool) (u : List Bool) (z : Cells) :
    Reaches machine (left 10 ((pairs u).reverse ++ pad p) z)
      (right 0 [0] (0 :: (pairs u ++ z))) := by
  rw [← reverse_reverse u]
  generalize u.reverse = v
  induction v generalizing z with
  | nil => cases p <;> exact ⟨2,rfl⟩
  | cons x v ih =>
    rw [reverse_cons,pairs,flatMap_append,reverse_append,append_assoc,append_assoc]
    have a : Reaches machine (left 10 (digit x :: 1 :: ((pairs v.reverse).reverse ++ pad p)) z)
        (left 10 ((pairs v.reverse).reverse ++ pad p) (1 :: digit x :: z)) := by
      cases x
      · exact (Reaches.atL_left machine (q := 10) (a := 1) (w := 1) (q' := 10)
          rfl _ _).trans (Reaches.atL_left machine (a := 1) (w := 1) rfl _ _)
      · exact (Reaches.atL_left machine (q := 10) (a := 0) (w := 0) (q' := 11)
          rfl _ _).trans (Reaches.atL_left machine (a := 1) (w := 1) rfl _ _)
    exact a.trans (ih _)

theorem final_bit (p : Bool) (u : List Bool) :
    ∃ r, scan p u = r ++ [p ^^ parity u] := by
  induction u generalizing p with
  | nil => exact ⟨[],by rw [parity,Bool.xor_false]; rfl⟩
  | cons x u ih =>
    obtain ⟨r,h⟩ := ih (p ^^ x)
    exact ⟨p :: r,by rw [scan,h,parity,← Bool.xor_assoc]; rfl⟩

def turn (p t : Bool) (u w : List Bool) :=
  right 0 (pad p) (0 :: (pairs u ++ 0 :: (bits w ++ pad t)))

theorem outbound (p t : Bool) (u w : List Bool) :
    Reaches machine (step machine (turn p t u w)) (right (dispatch (parity u))
      ((pairs (scan false u)).reverse ++ pad p) (bits w ++ pad t)) := by
  have h := integrate false u (pad p) (bits w ++ pad t)
  rw [Bool.false_xor] at h
  rw [turn,right,step_atR_right machine (q := 0) (a := 0) (w := 1) (q' := 2) rfl]
  exact h

theorem pop {x : Bool} {w : List Bool} (h : Good (x :: w)) (t : Bool) (l : Cells) :
    Reaches machine (right 5 l (bits (x :: w) ++ pad t))
      (left 10 l (0 :: (bits w ++ pad t))) := by
  cases h with
  | one => exact Reaches.atR_left machine (q := 5) (a := 1) (w := 0) (q' := 10) rfl l _
  | pair =>
    exact (Reaches.atR_right machine (q := 5) (a := 0) (w := 0) (q' := 6) rfl l _).trans
      ((Reaches.atR_left machine (a := 1) (w := 1) (q' := 4) rfl _ _).trans
      (Reaches.atL_left machine (a := 0) (w := 0) (q' := 10) rfl l _))

theorem emit (p t : Bool) (u w : List Bool) (h : Good w) (hc : parity u = false) :
    Reaches machine (right 4 ((pairs (scan false u)).reverse ++ pad p)
      (bits (false :: false :: w) ++ pad t))
      (turn true true (scan false u) (false :: w ++ token (parity w))) := by
  have a := sample h.one false t (0 :: ((pairs (scan false u)).reverse ++ pad p))
  rw [parity,Bool.false_xor,Bool.false_xor] at a
  refine ((Reaches.atR_right machine (q := 4) (a := 1) (w := 0) (q' := 7) rfl _ _).trans a).trans ?_
  obtain ⟨v,hv⟩ := final_bit false u
  rw [hc,Bool.false_xor] at hv
  rw [hv,turn,pairs,flatMap_append,reverse_append,append_assoc,append_assoc]
  exact (Reaches.atL_left machine (q := 10) (a := 0) (w := 0) (q' := 11) rfl _ _).trans
    ((Reaches.atL_left machine (a := 1) (w := 1) (q' := 10) rfl _ _).trans
      ((Reaches.atL_left machine (a := 1) (w := 1) (q' := 10) rfl _ _).trans
        (rewind p v _)))

theorem empty (p t : Bool) (u : List Bool) (hc : parity u = true) :
    Halts machine (turn p t u []) := by
  have a := outbound p t u []
  rw [hc] at a
  apply ((Reaches.of_step rfl).trans a).halts_of
  cases t <;> exact ⟨2,rfl⟩

/-! ## Safe simulations -/

def input (cs w : List Bool) := 0 :: (pairs (M7N3.Register.encode cs) ++ 0 :: bits w)

def atCommand (d : Nat) (s : Queue) (c : Config 12 2) : Prop :=
  s.1.length = 2^d ∧ Good s.2 ∧ ∃ (p t : Bool) (n : Nat), c =
    turn p t (replicate n false ++ M7N3.Register.encode s.1) s.2

theorem initial {d : Nat} {cs w : List Bool} (hl : cs.length = 2^d) (hw : Good w) :
    atCommand d (cs,w) (.running 0 (Tape.ofList (input cs w))) := by
  refine ⟨hl,hw,false,false,0,?_⟩
  rw [turn,show pad false = [] from rfl,append_nil]
  rfl

theorem command (d n : Nat) (b : Bool) (bs : List Bool) (hl : bs.length+1 = 2^d) :
    let u := replicate n false ++ M7N3.Register.encode (b :: bs)
    scan false u = replicate (n+1) false ++ M7N3.Register.encode (bs ++ [b]) ∧ parity u = b := by
  obtain ⟨hc,hp⟩ := M7N3.Register.cyclic d b bs hl
  dsimp only
  rw [(neutral _ _).1,(neutral _ _).2,hc,hp,replicate_append_cons,← cons_append,← replicate_succ]
  exact ⟨rfl,rfl⟩

variable {d : Nat} {s z : Queue} {c : Config 12 2}

theorem advance (h : atCommand d s c) (hs : next s = some z) (hz : z.1 ≠ []) :
    ∃ c', atCommand d z c' ∧ Opt.Reaches₁ machine.ostep c c' := by
  obtain ⟨cs,w⟩ := s
  obtain ⟨hl,hw,p,t,n,rfl⟩ := h
  cases cs with
  | nil => cases hs; exact absurd rfl hz
  | cons b bs =>
    change bs.length+1 = 2^d at hl
    obtain ⟨hc,hp⟩ := command d n b bs hl
    have a := outbound p t (replicate n false ++ M7N3.Register.encode (b :: bs)) w
    rw [hp] at a
    cases b with
    | true =>
      cases w with
      | nil => contradiction
      | cons x w =>
        cases hs
        refine ⟨_,⟨by simpa using hl,hw.tail,true,t,n+1,rfl⟩,?_⟩
        have g := a.trans ((pop hw t _).trans (rewind p _ _))
        rw [hc] at g
        exact Opt.reaches₁_ostep machine (Reaches.iter_pos rfl g) rfl
    | false =>
      match w with
      | [] | [false] | true :: _ | false :: true :: _ =>
        cases hs; exact absurd rfl hz
      | false :: false :: v =>
        cases hs
        refine ⟨_,⟨by simpa using hl,hw.tail.append (good_token _),true,true,n+1,rfl⟩,?_⟩
        have g := a.trans (emit p t _ v hw.tail.tail hp)
        rw [hc] at g
        exact Opt.reaches₁_ostep machine (Reaches.iter_pos rfl g) rfl

theorem failed (h : atCommand d s c) (hs : next s = none) : Opt.Halts machine.ostep c := by
  apply (halts_ostep_iff _ _).mpr
  obtain ⟨cs,w⟩ := s
  obtain ⟨hl,_,p,t,n,rfl⟩ := h
  match cs, w with
  | true :: bs, [] => exact empty _ _ _ (command d n true bs hl).2
  | true :: _, _ :: _ | [], _ => contradiction
  | false :: _, [] | false :: _, [false] | false :: _, true :: _
  | false :: _, false :: true :: _ | false :: _, false :: false :: _ => contradiction

theorem live {k : Nat} (h : Opt.runFor next k s = some z) (hz : z.1 ≠ []) : s.1 ≠ [] := by
  induction k generalizing s with
  | zero => exact (Option.some.inj h).symm ▸ hz
  | succ k ih =>
    rintro hs
    obtain ⟨cs,w⟩ := s
    change cs = [] at hs
    subst cs
    exact ih (s := ([],[])) h rfl

theorem steps (h : atCommand d s c) (hs : Opt.Reaches₁ next s z) (hz : z.1 ≠ []) :
    ∃ c', atCommand d z c' ∧ Opt.Reaches₁ machine.ostep c c' := by
  obtain ⟨k,hk⟩ := hs
  induction k generalizing s c with
  | zero =>
    have he : next s = some z := by
      rw [Opt.runFor] at hk
      cases he : next s <;> rw [he] at hk <;> exact hk
    exact advance h he hz
  | succ k ih =>
    rw [Opt.runFor] at hk
    cases he : next s with
    | none => rw [he] at hk; contradiction
    | some b =>
      rw [he,Option.bind_some] at hk
      obtain ⟨c',ha,hb⟩ := advance h he (live hk hz)
      obtain ⟨c'',hc,hd⟩ := ih ha hk
      exact ⟨c'',hc,hb.trans hd⟩

theorem stop (h : atCommand d s c) (hs : Opt.Halts next s) : Opt.Halts machine.ostep c := by
  obtain ⟨z,⟨k,hk⟩,he⟩ := hs
  cases k with
  | zero => exact failed h ((Option.some.inj hk).symm ▸ he)
  | succ k =>
    have hz : z.1 ≠ [] := by
      obtain ⟨cs,w⟩ := z
      intro hn
      change cs = [] at hn
      subst cs
      contradiction
    obtain ⟨_,ha,hb⟩ := steps h ⟨k,hk⟩ hz
    exact Opt.halts_of_reaches hb.to_reaches (failed ha he)

/-- An abstract simulation returning to a nonempty program at each
checkpoint lifts to the machine. An illegal sample could reach neither
a checkpoint nor a halt. -/
theorem lift {α : Type} {f : α → Option α} {R : α → Queue → Prop}
    (d : Nat) (sim : Opt.Simulates f next R) (nonempty : ∀ a z, R a z → z.1 ≠ []) :
    Opt.Simulates f machine.ostep (fun a c => ∃ s, R a s ∧ atCommand d s c) where
  step := by
    rintro a c b ⟨s,hr,hc⟩ ha
    obtain ⟨z,hz,hs⟩ := sim.step hr ha
    obtain ⟨c',hh,hg⟩ := steps hc hs (nonempty _ _ hz)
    exact ⟨c',⟨z,hz,hh⟩,hg⟩
  stop := by
    rintro a c ⟨s,hr,hc⟩ ha
    exact stop hc (sim.stop hr ha)

theorem halts_iff {α : Type} {f : α → Option α} {R : α → Queue → Prop}
    {a : α} {cs w : List Bool} (sim : Opt.Simulates f next R)
    (nonempty : ∀ a z, R a z → z.1 ≠ []) (hs : R a (cs,w))
    (hl : cs.length = 2^d) (hw : Good w) :
    HaltsFrom machine 0 (Tape.ofList (input cs w)) ↔ Opt.Halts f a := by
  rw [HaltsFrom,← halts_ostep_iff]
  exact (lift d sim nonempty).halts_iff ⟨_,hs,initial hl hw⟩

/-- Q and fifteen deletes on data 110101 visit all 24 entries. -/
example : input (false :: replicate 15 true) [false,false,true,false,true,false] =
    [0,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,1,1,0,1,0,1] := by
  rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
example :
    let c := Config.running (m := 12) (n := 2) 0 (Tape.ofList
      [0,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,1,1,0,1,0,1])
    (run machine 1622 c).isHalted = false ∧ (run machine 1623 c).isHalted = true := by
  exact ⟨rfl,rfl⟩

end Utmost.M12N2
