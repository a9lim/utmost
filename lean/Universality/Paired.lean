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

namespace Utmost.M11N2

/-- Standard-format TM (11, 2): `1RC1RB_0RF0RA_1RE1RD_1RB1RC_---0RG_0LJ0LJ_0RH1RG_0RI1RH_0RD1RG_0LK1LJ_0RA1LJ` -/
def machine : Utmost.TM 11 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 0, 1 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .R ⟨5, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨0, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨4, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 4, 0 => .halt
  | 4, 1 => .step ⟨0, by omega⟩ .R ⟨6, by omega⟩
  | 5, 0 => .step ⟨0, by omega⟩ .L ⟨9, by omega⟩
  | 5, 1 => .step ⟨0, by omega⟩ .L ⟨9, by omega⟩
  | 6, 0 => .step ⟨0, by omega⟩ .R ⟨7, by omega⟩
  | 6, 1 => .step ⟨1, by omega⟩ .R ⟨6, by omega⟩
  | 7, 0 => .step ⟨0, by omega⟩ .R ⟨8, by omega⟩
  | 7, 1 => .step ⟨1, by omega⟩ .R ⟨7, by omega⟩
  | 8, 0 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 8, 1 => .step ⟨1, by omega⟩ .R ⟨6, by omega⟩
  | 9, 0 => .step ⟨0, by omega⟩ .L ⟨10, by omega⟩
  | 9, 1 => .step ⟨1, by omega⟩ .L ⟨9, by omega⟩
  | 10, 0 => .step ⟨0, by omega⟩ .R ⟨0, by omega⟩
  | 10, 1 => .step ⟨1, by omega⟩ .L ⟨9, by omega⟩
  | _, _ => .halt

end Utmost.M11N2

namespace Utmost.M12N2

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

end Utmost.M12N2

namespace Utmost.Paired

open List
open M7N3 (parity parity_append scan Queue neutral)

-- Each specialization fixes one of the two tables locally.
@[class] inductive Style
  | eleven
  | twelve

section

variable [v : Style]

def size := match v with | .eleven => 11 | .twelve => 12

instance : NeZero size := by cases v <;> exact ⟨by decide⟩

def table : (s : Style) → TM (@size s) 2
  | .eleven => M11N2.machine
  | .twelve => M12N2.machine

abbrev machine := table v

/-- Logical true denotes a zero on the tape, the digit we count. -/
def token (b : Bool) : List Bool :=
  true :: replicate ((match v with | .eleven => 3 | .twelve => 6) + if b then 0 else 2) false

@[simp] theorem parity_token (b : Bool) : parity (token b) = true := by
  cases v <;> cases b <;> rfl

/-- At rest each zero has a one immediately after it. -/
inductive Good : List Bool → Prop
  | nil : Good []
  | one {w} : Good w → Good (false :: w)
  | pair {w} : Good w → Good (true :: false :: w)

omit v in
theorem Good.append {u v} (h : Good u) (g : Good v) : Good (u ++ v) := by
  induction h with
  | nil => exact g
  | one _ ih => exact ih.one
  | pair _ ih => exact ih.pair

omit v in
theorem Good.tail {b w} (h : Good (b :: w)) : Good w := by
  cases h with
  | one h => exact h
  | pair h => exact h.one

theorem good_token (b : Bool) : Good (token b) := by
  cases v <;> cases b <;> simp only [token] <;> repeat constructor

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
abbrev left (q : Fin size) (l r : Cells) : Config size 2 := .running q (Tape.atL l r)
abbrev right (q : Fin size) (l r : Cells) : Config size 2 := .running q (Tape.atR l r)
def digit (b : Bool) : Fin 2 := if b then 0 else 1
def bits (w : List Bool) := w.map digit
def pairs (u : List Bool) : Cells := u.flatMap (fun x => [1,digit x])
def pad (p : Bool) : Cells := if p then [0] else []

def forward (p : Bool) : Fin size := if p then 1 else 2
def value (p : Bool) : Fin size := if p then 0 else 3
def dispatch (p : Bool) : Fin size := if p then 5 else 4

theorem marker (p : Bool) : machine.trans (forward p) 1 =
    .step (digit p) .R (value p) := by cases v <;> cases p <;> rfl

theorem read_value (p x : Bool) : machine.trans (value p) (digit x) =
    .step 1 .R (forward (p ^^ x)) := by cases v <;> cases p <;> cases x <;> rfl

theorem delimiter (p : Bool) : machine.trans (forward p) 0 =
    .step (digit p) .R (dispatch p) := by cases v <;> cases p <;> rfl

omit v in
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

def count (p : Bool) : Fin size := match v with
  | .eleven => if p then 7 else 6
  | .twelve => if p then 8 else 7

def walk : Fin size := match v with | .eleven => 9 | .twelve => 10
def afterZero : Fin size := match v with | .eleven => 10 | .twelve => 11

def trail : Cells := match v with | .eleven => [0,0] | .twelve => [0]
def endPad (t : Bool) := if t then trail else []

theorem back_zero : machine.trans walk 0 = .step 0 .L afterZero := by cases v <;> rfl
theorem back_one : machine.trans walk 1 = .step 1 .L walk := by cases v <;> rfl
theorem past_zero : machine.trans afterZero 1 = .step 1 .L walk := by cases v <;> rfl

/-- Returning across a double zero invokes the left turn again.
Each such turn adds two further ones. -/
private def tailRun (n : Nat) (l : Cells) :=
  left afterZero l (0 :: replicate n 1 ++ trail)

theorem close_odd (t : Bool) (l : Cells) :
    Reaches machine (right (count true) l (endPad t)) (left afterZero l (bits (token true) ++ trail)) := by
  cases v
  · letI : Style := .eleven
    have a : Reaches machine (right 7 l (endPad t)) (left 9 (0 :: l) (replicate 3 1 ++ [0,0])) :=
      by cases t <;> exact ⟨18,rfl⟩
    exact a.trans (Reaches.atL_left machine back_zero l _)
  · letI : Style := .twelve
    have a : Reaches machine (right 8 l (endPad t)) (tailRun 2 (0 :: 0 :: l)) := by
      cases t <;> exact ⟨9,rfl⟩
    have b : Reaches machine (tailRun 2 (0 :: 0 :: l)) (tailRun 4 (0 :: l)) := ⟨11,rfl⟩
    have c : Reaches machine (tailRun 4 (0 :: l)) (left 10 (0 :: l) (replicate 6 1 ++ [0])) :=
      ⟨14,rfl⟩
    exact ((a.trans b).trans c).trans (Reaches.atL_left machine back_zero l _)

theorem close (p t : Bool) (l : Cells) :
    Reaches machine (right (count p) l (endPad t))
      (left afterZero l (bits (token p) ++ trail)) := by
  cases p with
  | true => exact close_odd t l
  | false =>
    have a : Reaches machine (right (count false) l (endPad t))
        (right (count true) (0 :: l) []) := by cases v <;> cases t <;> exact ⟨1,rfl⟩
    refine ((a.trans (close_odd false _)).trans ?_).trans (Reaches.atL_left machine back_zero l _)
    cases v
    · exact ⟨14,rfl⟩
    · exact ⟨18,rfl⟩

def back : List Bool → Fin size
  | false :: _ => walk
  | _ => afterZero

theorem return_one (w : List Bool) : machine.trans (back w) 1 = .step 1 .L walk := by
  cases w with
  | nil => exact past_zero
  | cons b =>
    cases b
    · exact back_one
    · exact past_zero

theorem sample {w : List Bool} (h : Good w) (p t : Bool) (l : Cells) :
    Reaches machine (right (count p) l (bits w ++ endPad t))
      (left (back w) l (bits (w ++ token (p ^^ parity w)) ++ trail)) := by
  induction h generalizing l p with
  | nil =>
    rw [parity,Bool.xor_false]
    exact close p t l
  | @one w h ih =>
    rw [parity,Bool.false_xor]
    have a : machine.trans (count p) 1 = .step 1 .R (count p) := by cases v <;> cases p <;> rfl
    exact (Reaches.atR_right machine a l _).trans ((ih p (1 :: l)).trans
      (Reaches.atL_left machine (return_one w) l _))
  | @pair w h ih =>
    rw [parity,parity,Bool.false_xor,← Bool.xor_assoc]
    have a : Reaches machine (right (count p) l (0 :: 1 :: (bits w ++ endPad t)))
        (right (count (p ^^ true)) (1 :: 0 :: l) (bits w ++ endPad t)) := by
      have hq : ∃ q, machine.trans (count p) 0 = .step 0 .R q ∧
          machine.trans q 1 = .step 1 .R (count (p ^^ true)) := by
        cases v <;> cases p <;> exact ⟨_,rfl,rfl⟩
      obtain ⟨_,hz,ho⟩ := hq
      exact (Reaches.atR_right machine hz l _).trans (Reaches.atR_right machine ho _ _)
    exact (a.trans (ih _ _)).trans ((Reaches.atL_left machine (return_one w) (0 :: l) _).trans
      (Reaches.atL_left machine back_zero l _))

theorem rewind (p : Bool) (u : List Bool) (z : Cells) :
    Reaches machine (left walk ((pairs u).reverse ++ pad p) z)
      (right 0 [0] (0 :: (pairs u ++ z))) := by
  rw [← reverse_reverse u]
  generalize u.reverse = rev
  induction rev generalizing z with
  | nil => cases v <;> cases p <;> exact ⟨2,rfl⟩
  | cons x v ih =>
    rw [reverse_cons,pairs,flatMap_append,reverse_append,append_assoc,append_assoc]
    have a : Reaches machine (left walk (digit x :: 1 :: ((pairs v.reverse).reverse ++ pad p)) z)
        (left walk ((pairs v.reverse).reverse ++ pad p) (1 :: digit x :: z)) := by
      cases x
      · exact (Reaches.atL_left machine back_one _ _).trans
          (Reaches.atL_left machine back_one _ _)
      · exact (Reaches.atL_left machine back_zero _ _).trans
          (Reaches.atL_left machine past_zero _ _)
    exact a.trans (ih _)

omit v in
theorem final_bit (p : Bool) (u : List Bool) :
    ∃ r, scan p u = r ++ [p ^^ parity u] := by
  induction u generalizing p with
  | nil => exact ⟨[],by rw [parity,Bool.xor_false]; rfl⟩
  | cons x u ih =>
    obtain ⟨r,h⟩ := ih (p ^^ x)
    exact ⟨p :: r,by rw [scan,h,parity,← Bool.xor_assoc]; rfl⟩

def start (p : Bool) (u : List Bool) (z : Cells) :=
  right 0 (pad p) (0 :: (pairs u ++ 0 :: z))

def turn (p t : Bool) (u w : List Bool) := start p u (bits w ++ endPad t)

theorem outbound (p : Bool) (u : List Bool) (z : Cells) :
    Reaches machine (step machine (start p u z)) (right (dispatch (parity u))
      ((pairs (scan false u)).reverse ++ pad p) z) := by
  have h := integrate false u (pad p) z
  rw [Bool.false_xor] at h
  have a : machine.trans 0 0 = .step 1 .R 2 := by cases v <;> rfl
  rw [start,right,step_atR_right machine a]
  exact h

theorem pop {x : Bool} {w : List Bool} (h : Good (x :: w)) (t : Bool) (l : Cells) :
    Reaches machine (right 5 l (bits (x :: w) ++ endPad t))
      (left walk l (0 :: (bits w ++ endPad t))) := by
  have a : machine.trans 5 1 = .step 0 .L walk := by cases v <;> rfl
  cases h with
  | one => exact Reaches.atR_left machine a l _
  | pair =>
    cases v
    · letI : Style := .eleven
      exact Reaches.atR_left machine (q := 5) (a := 0) (w := 0) (q' := walk) rfl l _
    · letI : Style := .twelve
      exact (Reaches.atR_right machine (q := 5) (a := 0) (w := 0) (q' := 6) rfl l _).trans
        ((Reaches.atR_left machine (a := 1) (w := 1) (q' := 4) rfl _ _).trans
        (Reaches.atL_left machine (a := 0) (w := 0) (q' := walk) rfl l _))

theorem emit (p t : Bool) (u w : List Bool) (h : Good w) (hc : parity u = false) :
    Reaches machine (right 4 ((pairs (scan false u)).reverse ++ pad p)
      (bits (false :: false :: w) ++ endPad t))
      (turn true true (scan false u) (false :: w ++ token (parity w))) := by
  have a := sample h.one false t (0 :: ((pairs (scan false u)).reverse ++ pad p))
  rw [parity,Bool.false_xor,Bool.false_xor] at a
  have b : machine.trans 4 1 = .step 0 .R (count false) := by cases v <;> rfl
  refine ((Reaches.atR_right machine b _ _).trans a).trans ?_
  obtain ⟨v,hv⟩ := final_bit false u
  rw [hc,Bool.false_xor] at hv
  rw [hv,turn,start,pairs,flatMap_append,reverse_append,append_assoc,append_assoc]
  exact (Reaches.atL_left machine back_zero _ _).trans
    ((Reaches.atL_left machine past_zero _ _).trans
      ((Reaches.atL_left machine back_one _ _).trans
        (rewind p v _)))

/-! ## Safe simulations -/

def input (cs w : List Bool) := 0 :: (pairs (M7N3.Register.encode cs) ++ 0 :: bits w)

/-- The smaller machine tests for exhaustion on the next sample.
It needs at least one sample in the cyclic program. -/
def ready (cs : List Bool) := v = .twelve ∨ false ∈ cs

theorem rotate {b : Bool} {bs : List Bool} (h : ready (b :: bs)) : ready (bs ++ [b]) := by
  simpa [ready,or_comm,or_left_comm,or_assoc] using h

def atCommand (d : Nat) (s : Queue) (c : Config size 2) : Prop :=
  s.1.length = 2^d ∧ ready s.1 ∧ Good s.2 ∧ ∃ (p t : Bool) (n : Nat), c =
    turn p t (replicate n false ++ M7N3.Register.encode s.1) s.2

theorem initial {d : Nat} {cs w : List Bool} (hl : cs.length = 2^d) (hw : Good w) (hr : ready cs) :
    atCommand d (cs,w) (.running 0 (Tape.ofList (input cs w))) := by
  refine ⟨hl,hr,hw,false,false,0,?_⟩
  rw [turn,start,show pad false = [] from rfl,show endPad false = [] from rfl,append_nil]
  rfl

omit v in
theorem command (d n : Nat) (b : Bool) (bs : List Bool) (hl : bs.length+1 = 2^d) :
    let u := replicate n false ++ M7N3.Register.encode (b :: bs)
    scan false u = replicate (n+1) false ++ M7N3.Register.encode (bs ++ [b]) ∧ parity u = b := by
  obtain ⟨hc,hp⟩ := M7N3.Register.cyclic d b bs hl
  dsimp only
  rw [(neutral _ _).1,(neutral _ _).2,hc,hp,replicate_append_cons,← cons_append,← replicate_succ]
  exact ⟨rfl,rfl⟩

end

section Eleven

local instance : Style := .eleven

theorem dry (d : Nat) (pref : List Bool) (n k : Nat) (p : Bool) (bs : List Bool)
    (hl : (pref ++ false :: bs).length = 2^d) :
    Halts machine (start p (replicate n false ++ M7N3.Register.encode (pref ++ false :: bs))
      (replicate k 0)) := by
  induction pref generalizing p n k bs with
  | nil =>
    have a := outbound p (replicate n false ++ M7N3.Register.encode (false :: bs))
      (replicate k 0)
    rw [(command d n false bs hl).2] at a
    apply ((Reaches.of_step rfl).trans a).halts_of
    cases k <;> exact ⟨1,rfl⟩
  | cons b pref ih =>
    obtain ⟨hc,hp⟩ := command d n b (pref ++ false :: bs) hl
    have a := outbound p (replicate n false ++ M7N3.Register.encode (b :: (pref ++ false :: bs)))
      (replicate k 0)
    rw [hp] at a
    apply ((Reaches.of_step rfl).trans a).halts_of
    cases b with
    | false => cases k <;> exact ⟨1,rfl⟩
    | true =>
      have g (l : Cells) : Reaches machine (right 5 l (replicate k 0))
          (left walk l (0 :: replicate (k-1) 0)) := by
        cases k with
        | zero => exact Reaches.atR_nil_left machine (q := 5) (w := 0) (q' := walk) rfl l
        | succ k =>
          rw [replicate_succ]
          exact Reaches.atR_left machine (q := 5) (a := 0) (w := 0) (q' := walk) rfl l _
      apply ((g _).trans (rewind p _ _)).halts_of
      rw [hc,append_assoc,cons_append]
      exact ih (n+1) (k-1) true (bs ++ [true]) (by simpa [Nat.add_assoc] using hl)

end Eleven

variable [v : Style]

variable {d : Nat} {s z : Queue} {c : Config size 2}

theorem advance (h : atCommand d s c) (hs : next s = some z) (hz : z.1 ≠ []) :
    ∃ c', atCommand d z c' ∧ Opt.Reaches₁ machine.ostep c c' := by
  obtain ⟨cs,w⟩ := s
  obtain ⟨hl,hr,hw,p,t,n,rfl⟩ := h
  cases cs with
  | nil => cases hs; exact absurd rfl hz
  | cons b bs =>
    change bs.length+1 = 2^d at hl
    obtain ⟨hc,hp⟩ := command d n b bs hl
    have a := outbound p (replicate n false ++ M7N3.Register.encode (b :: bs)) (bits w ++ endPad t)
    rw [hp] at a
    cases b with
    | true =>
      cases w with
      | nil => contradiction
      | cons x w =>
        cases hs
        refine ⟨_,⟨by simpa using hl,rotate hr,hw.tail,true,t,n+1,rfl⟩,?_⟩
        have g := a.trans ((pop hw t _).trans (rewind p _ _))
        rw [hc] at g
        exact Opt.reaches₁_ostep machine (Reaches.iter_pos rfl g) rfl
    | false =>
      match w with
      | [] | [false] | true :: _ | false :: true :: _ =>
        cases hs; exact absurd rfl hz
      | false :: false :: v =>
        cases hs
        refine ⟨_,⟨by simpa using hl,rotate hr,hw.tail.append (good_token _),true,true,n+1,rfl⟩,?_⟩
        have g := a.trans (emit p t _ v hw.tail.tail hp)
        rw [hc] at g
        exact Opt.reaches₁_ostep machine (Reaches.iter_pos rfl g) rfl

theorem failed (h : atCommand d s c) (hs : next s = none) : Opt.Halts machine.ostep c := by
  apply (halts_ostep_iff _ _).mpr
  obtain ⟨cs,w⟩ := s
  obtain ⟨hl,hr,_,p,t,n,rfl⟩ := h
  match cs, w with
  | true :: bs, [] =>
    cases v
    · letI : Style := .eleven
      have hh : false ∈ true :: bs := hr.resolve_left (by intro h; cases h)
      obtain ⟨pref,rest,he⟩ := append_of_mem hh
      change (true :: bs).length = 2^d at hl
      rw [he] at hl
      change Halts machine (turn p t (replicate n false ++ M7N3.Register.encode (true :: bs)) [])
      rw [he]
      cases t
      · exact dry d pref n 0 p rest hl
      · exact dry d pref n 2 p rest hl
    · letI : Style := .twelve
      have a := outbound p (replicate n false ++ M7N3.Register.encode (true :: bs)) (endPad t)
      rw [(command d n true bs hl).2] at a
      apply ((Reaches.of_step rfl).trans a).halts_of
      cases t <;> exact ⟨2,rfl⟩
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
    (hl : cs.length = 2^d) (hw : Good w) (hr : ready cs) :
    HaltsFrom machine 0 (Tape.ofList (input cs w)) ↔ Opt.Halts f a := by
  rw [HaltsFrom,← halts_ostep_iff]
  exact (lift d sim nonempty).halts_iff ⟨_,hs,initial hl hw hr⟩

end Utmost.Paired
