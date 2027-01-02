import Decidability.M4N2.Gliders.T19M7.Control.T19Balance

/-!
# Indexing an arbitrary binary table

The table goes on the left. The query goes on the right in unary.
A fixed pair of instruction blocks works for every table size.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Lookup

open Utmost Control Formula Balance
open Row (header mark)

variable {a b : Bool} {v w x y z : Word} {n : Nat}

def second : Word := [I,I,I,O,O,O,O,I,O,I,I,I,I,I,I,I,I,I,O,O,I,O,O,O,I,O,O,O,I,O,I,I,I,O,O,O,O,I,O,I,I,I,I,I,I,I,I,I,O,O,I,O,O,O,I,O,O,O,I,O,I,I,I,I,I,O,O,O,O,I,O,I,I,I,I,I,I,I,O,O,I,O,O,O,I,O,O,O,I,O,I,I,I,I,I,I,I,O,O,O,O,I,O,I,O,O,I,O,O,O,I,O,O,O,I,O,I,I,I,O,O,O,O,I,O,I,I,I,O,O,I,O,O,O,I,O,O,O,I,O] -- 11100001011111111100100010001011100001011111111100100010001011111000010111111100100010001011111110000101001000100010111000010111001000100010
def terminal : Word := [I,O,I,I,O,I,I,I,O,O,I,O,O,O,I,O,I,O,O,O,I,O,O] -- 10110111001000101000100
def yes : Word := [I,I,I,I,I,I,I,O,O,O,O,I,O,O,O,O,O,I,O,I,O] -- 111111100001000001010
def write : Word := [O,I,I,O,I,I,O,I,O,I,I,I,O,O,I,O,I,O,I,I,O,I,I,O,I,O,O,I,O,I,O,O,O,I,O,I,I,O,I,I,O,I,O,I,O,O,I,I,O,O,I,O,O,I,O,O,O,I,O,O,I,I,I,O,O,O,I,I,O,O,I,O,I,O,I,I,O,I,I,O,I,O,I,O,O,O,I,I,O,O,I,O,I] -- T00T00T0T000TT0T0T00T00T0TT0T0TTT0T00T00T0T0TT00TT0TT0TTT0TT000TTT00TT0T0T00T00T0T0TTT00TT0T0
def again : Word := [O,I,I,O,I,I,O,I,O,I,I,I,O,O,I,O,I,O,I,I,O,I,I,O,I,O,O,I,O,I,O,O,O,I,O,I,I,O,I,I,O,I,O,I,O,O,I,I,O,O,I,O,O,I,O,I,I,O,I,I,O,I,O,I,O,O,O,I,I,O,O,I,O,I,O,I,I,O,I,I,O,I,O,I,O,O,O,I,I,O,O,I,O,I] -- T00T00T0T000TT0T0T00T00T0TT0T0TTT0T00T00T0T0TT00TT0TT0T00T00T0T0TTT00TT0T0T00T00T0T0TTT00TT0T0
def closing : Word := [O,I,I,I,O,I,O,I,I,I,O,I,O,I,O,I,O,I] -- T000T0T000T0T0T0T0

def record (b : Bool) := if b then stripe else stripe ++ second
def post (b : Bool) := if b then copyOp else again ++ copyOp
def first (b : Bool) := if b then passOp else write ++ passOp
def front (b : Bool) := (if b then again else write) ++ passOp
def block (b : Bool) := front b ++ (passOp ++ (passOp ++ passOp))

set_option maxRecDepth 48000
set_option maxHeartbeats 16000000

theorem readHead (b : Bool) :
    Replay.peel 1800 (first b) header = some (O :: post b) := by
  cases b <;> decide +kernel

theorem readBoth (b : Bool) :
    Replay.peel 1800 (front b) header = some (O :: post false) := by
  cases b <;> decide +kernel

theorem same (b : Bool) (a : Acts (first false) (header ++ x) y) :
    Acts (front b) (header ++ x) y :=
  Replay.peel_ok _ (readBoth b) (Row.peel_back _ (readHead false) a)

theorem frontYes (b : Bool) : Sends (front b) yes yes := by
  apply Balance.passed
  cases b <;> decide +kernel

theorem readRecord (b : Bool) :
    Replay.peel 600 [O] (record b) = some (O :: post b) := by
  cases b <;> decide +kernel

theorem liftThrough (a b : Bool) (t : Acts (first a) (header ++ x) y) (u : Acts (post b) y z) :
    Acts (first b) (header ++ (record a ++ x)) z := by
  have v := Row.peel_back _ (readHead a) t
  have d := Replay.peel_ok _ (readRecord a) v
  cases d with
  | call j h =>
    cases h
    exact Replay.peel_ok _ (readHead b) (.call j u)

theorem restore (b : Bool) (x : Word) :
    Acts (post b) (header ++ x) (header ++ (record b ++ x)) := by
  rw [← List.append_assoc]
  apply run_ok (n := 120)
  cases b <;> decide +kernel

theorem relay (b : Bool) : Sends (post b) flag flag := by
  apply Balance.passed
  cases b <;> decide +kernel

theorem transmit (b : Bool) : Sends (first b) yes yes := by
  apply Balance.passed
  cases b <;> decide +kernel

theorem passTrap (b : Bool) : Sends (first b) (header ++ trap) (header ++ trap) := by
  apply Balance.passed
  cases b <;> decide +kernel

theorem passMiss : Sends (first false) (header ++ miss) (header ++ trap) :=
  Balance.passed (by decide +kernel)

theorem chooseYes : Sends (block true) flag yes := Balance.passed (by decide +kernel)
theorem chooseNo : Sends (block false) flag (header ++ (stripe ++ miss)) :=
  Balance.passed (by decide +kernel)

theorem endYes : Sends closing yes (state 4) := Balance.passed (by decide +kernel)
theorem endFlag : Sends closing flag (state 0) := Balance.passed (by decide +kernel)
theorem endHead : Sends closing header (state 0) := Balance.passed (by decide +kernel)

theorem enter (x : Word) : Acts [O] (terminal ++ x) (flag ++ x) :=
  run_ok (n := 120) (by decide +kernel) x

/-- Under a header, some n means n+1 passes until selection.
None stores a permanent negative answer. -/
inductive Store : Value → Word → Prop where
  | start (x : Word) : Store (some 0) (terminal ++ x)
  | more {n : Nat} {x : Word} : Store (some n) x → Store (some (n+1)) (mark ++ x)
  | trapAt (x : Word) : Store none (trap ++ x)
  | missAt (x : Word) : Store none (miss ++ x)
  | pad {c : Value} {x : Word} (b : Bool) : Store c x → Store c (record b ++ x)

def Ready : Value → Word → Prop
  | some 0, w => ∃ x, w = flag ++ x
  | some (n+1), w => ∃ x, w = header ++ x ∧ Store (some n) x
  | none, w => ∃ x, w = header ++ x ∧ Store none x

variable {c : Value}

theorem transport (b : Bool) (h : Ready c w) :
    ∃ y, Acts (post b) w y ∧ Ready c y := by
  match c with
  | none =>
    obtain ⟨x,rfl,h⟩ := h
    exact ⟨_,restore b _,_,rfl,.pad _ h⟩
  | some (n+1) =>
    obtain ⟨x,rfl,h⟩ := h
    exact ⟨_,restore b _,_,rfl,.pad _ h⟩
  | some 0 =>
    obtain ⟨x,rfl⟩ := h
    obtain ⟨_,f⟩ := relay b
    exact ⟨_,f x,_,rfl⟩

theorem perform (b : Bool) (a : Acts [O] x y) (t : Acts (post b) y z) :
    Acts (first b) (header ++ x) z := by
  cases a with
  | call j u =>
    cases u
    exact Replay.peel_ok _ (readHead b) (.call j t)

theorem stay {p u v : Word} (a : Sends p (header ++ u) (header ++ v))
    (h : ∀ t, Store none (v ++ t)) (x : Word) :
    ∃ y, Acts p (header ++ (u ++ x)) y ∧ Ready none y := by
  obtain ⟨_,d⟩ := a
  have t := d x
  rw [List.append_assoc,List.append_assoc] at t
  exact ⟨_,t,_,rfl,h _⟩

theorem resolve (b : Bool) (h : Store c x) :
    ∃ y, Acts (first b) (header ++ x) y ∧ Ready c y := by
  induction h generalizing b with
  | start x =>
    obtain ⟨_,a⟩ := relay b
    exact ⟨_,perform b (enter _) (a x),_,rfl⟩
  | more h =>
    exact ⟨_,perform b (Row.terminal _) (restore b _),_,rfl,.pad _ h⟩
  | trapAt x => exact stay (passTrap b) .trapAt x
  | missAt x =>
    cases b
    · exact stay passMiss .trapAt x
    · exact stay popMiss .missAt x
  | pad a _ ih =>
    obtain ⟨_,d,h⟩ := ih a
    obtain ⟨_,t,g⟩ := transport b h
    exact ⟨_,liftThrough a b d t,g⟩

theorem consume (b : Bool) (h : Ready (some (n+1)) w) :
    ∃ y, Acts (first b) w y ∧ Ready (some n) y := by
  obtain ⟨_,rfl,h⟩ := h
  exact resolve b h

theorem skip (b : Bool) (h : Ready (some (4*(n+1))) w) :
    ∃ y, Acts (block b) w y ∧ Ready (some (4*n)) y := by
  rw [Nat.mul_succ] at h
  have hw : ∃ t, w = header ++ t := by
    obtain ⟨t,g,_⟩ := h
    exact ⟨t,g⟩
  obtain ⟨t,rfl⟩ := hw
  obtain ⟨_,a,h⟩ := consume false h
  have a := same b a
  obtain ⟨_,u,h⟩ := consume true h
  obtain ⟨_,v,h⟩ := consume true h
  obtain ⟨_,t,h⟩ := consume true h
  exact ⟨_,a.append (u.append (v.append t)),h⟩

def Answer : Bool → Word → Prop
  | true, w => ∃ x, w = yes ++ x
  | false, w => Ready none w

theorem choose (b : Bool) (h : Ready (some 0) w) :
    ∃ y, Acts (block b) w y ∧ Answer b y := by
  obtain ⟨x,rfl⟩ := h
  cases b with
  | true =>
    obtain ⟨_,t⟩ := chooseYes
    exact ⟨_,t x,_,rfl⟩
  | false =>
    obtain ⟨_,t⟩ := chooseNo
    have d := t x
    rw [List.append_assoc,List.append_assoc] at d
    exact ⟨_,d,_,rfl,.pad true (.missAt _)⟩

theorem stable (b : Bool) (h : Answer a w) :
    ∃ y, Acts (first b) w y ∧ Answer a y := by
  cases a with
  | true =>
    obtain ⟨x,rfl⟩ := h
    obtain ⟨_,t⟩ := transmit b
    exact ⟨_,t x,_,rfl⟩
  | false =>
    obtain ⟨_,rfl,t⟩ := h
    exact resolve b t

theorem frontKeep (b : Bool) (h : Answer a w) :
    ∃ y, Acts (front b) w y ∧ Answer a y := by
  cases a with
  | true =>
    obtain ⟨x,rfl⟩ := h
    obtain ⟨_,t⟩ := frontYes b
    exact ⟨_,t x,_,rfl⟩
  | false =>
    obtain ⟨_,rfl,t⟩ := h
    obtain ⟨_,d,r⟩ := resolve false t
    exact ⟨_,same b d,r⟩

theorem keep (b : Bool) (h : Answer a w) :
    ∃ y, Acts (block b) w y ∧ Answer a y := by
  obtain ⟨_,e,t⟩ := frontKeep b h
  obtain ⟨_,u,t⟩ := stable true t
  obtain ⟨_,v,t⟩ := stable true t
  obtain ⟨_,g,t⟩ := stable true t
  exact ⟨_,e.append (u.append (v.append g)),t⟩

def atBit (xs : List Bool) (n : Nat) := (xs[n]?).getD false
def body (xs : List Bool) := xs.flatMap block
def runCode (xs : List Bool) := passOp ++ (body xs ++ closing)
def labelOf (b : Bool) : Nat := if b then 4 else 0

def Out (p x : Word) (b : Bool) := ∃ y, Acts p x (state (labelOf b) ++ y)

theorem Out.before {p q : Word} (t : Out q y a) (e : Acts p x y) :
    Out (p ++ q) x a := by
  obtain ⟨_,u⟩ := t
  exact ⟨_,e.append u⟩

theorem done (xs : List Bool) (h : Answer a w) : Out (body xs ++ closing) w a := by
  induction xs generalizing w with
  | nil =>
    cases a with
    | true =>
      obtain ⟨x,rfl⟩ := h
      obtain ⟨_,d⟩ := endYes
      exact ⟨_,d x⟩
    | false =>
      obtain ⟨x,rfl,_⟩ := h
      obtain ⟨_,d⟩ := endHead
      exact ⟨_,d x⟩
  | cons b xs ih =>
    obtain ⟨_,e,t⟩ := keep b h
    change Out (block b ++ body xs ++ closing) w a
    rw [List.append_assoc]
    exact (ih t).before e

theorem lookup (xs : List Bool) (n : Nat) (h : Ready (some (4*n)) w) :
    Out (body xs ++ closing) w (atBit xs n) := by
  induction xs generalizing n w with
  | nil =>
    rw [atBit,List.getElem?_nil]
    cases n with
    | zero =>
      obtain ⟨x,rfl⟩ := h
      obtain ⟨_,d⟩ := endFlag
      exact ⟨_,d x⟩
    | succ n =>
      rw [Nat.mul_succ] at h
      obtain ⟨x,rfl,_⟩ := h
      obtain ⟨_,d⟩ := endHead
      exact ⟨_,d x⟩
  | cons b xs ih =>
    change Out (block b ++ body xs ++ closing) w _
    rw [List.append_assoc]
    cases n with
    | zero =>
      obtain ⟨_,e,t⟩ := choose b h
      exact (done xs t).before e
    | succ n =>
      obtain ⟨_,e,t⟩ := skip b h
      exact (ih n t).before e

def index : Nat → Word → Word
  | 0, x => terminal ++ x
  | n+1, x => mark ++ index n x

theorem stored (n : Nat) (x : Word) : Store (some n) (index n x) := by
  induction n with
  | zero => exact .start _
  | succ n ih => exact .more ih

theorem result (xs : List Bool) (n : Nat) (x : Word) :
    Out (runCode xs) (header ++ index (4*n) x) (atBit xs n) := by
  obtain ⟨_,e,t⟩ := resolve true (stored (4*n) x)
  exact (lookup xs n t).before e

def left (xs : List Bool) := stream (runCode xs) ++ [I,I,I]
def right (n : Nat) (x : Word) := chunk 0 (header ++ index (4*n) x)
def input (xs : List Bool) (n : Nat) (x : Word) :=
  Tape.atL (left xs) (right n x)

theorem machine (xs : List Bool) (n : Nat) (x : Word) :
    HaltsFrom (TM.ofCode 4 2 3854597411) 0 (input xs n x) ↔ atBit xs n = true := by
  rw [← show Live.M = TM.ofCode 4 2 3854597411 from Live.machine_eq.symm]
  obtain ⟨v,a⟩ := result xs n x
  apply (Formula.halts_iff (placement a [I,I,I])).trans
  cases atBit xs n with
  | true => exact ⟨fun _ => rfl,fun _ => accept v⟩
  | false => exact ⟨fun h => (reject v h).elim,by intro h; contradiction⟩

theorem fixed : ∀ b : Bool, (stream (block b)).length = 372 := by
  decide +kernel

theorem length_left (xs : List Bool) : (left xs).length = 86 + 372*xs.length := by
  have t : (stream (body xs)).length = 372*xs.length := by
    induction xs with
    | nil => rfl
    | cons b xs ih =>
      change (stream (block b ++ body xs)).length = _
      rw [stream_append,List.length_append,ih,fixed,List.length_cons,Nat.mul_succ,Nat.add_comm]
  rw [left,runCode,stream_append,stream_append]
  simp only [List.length_append,t,show (stream passOp).length = 58 by rfl,
    show (stream closing).length = 25 by rfl,show ([I,I,I] : Word).length = 3 by rfl]
  omega

theorem length_right (n : Nat) (x : Word) :
    (right n x).length = 43 + 64*n + x.length := by
  have t (k : Nat) : (index k x).length = 23 + 16*k + x.length := by
    induction k with
    | zero => rw [index,List.length_append]; rfl
    | succ k ih =>
      rw [index,List.length_append,ih,show mark.length = 16 by rfl]
      omega
  rw [right,chunk,put,List.length_cons,List.length_cons,List.length_append,t,
    show header.length = 18 by rfl]
  omega

def seedWord : Word := [I,O,I,I,O,I,O,O,O,O,I,I,I,O,O] -- 101101000011100
def tailCode : Word := [O,I,I,I,O,I,O,I,I,I,O,I,O,I,O,I]
theorem wrapping : tailCode ++ cycle = closing := rfl
theorem init (x : Word) : Acts cycle (seedWord ++ x) (header ++ x) :=
  run_ok (n := 120) (by decide +kernel) x

def packed (xs : List Bool) (n : Nat) (x : Word) :=
  I :: (Formula.wire (I :: (passOp ++ (body xs ++ tailCode))) ++ [O,I]) ++
    (seedWord ++ index (4*n) x)

theorem single (xs : List Bool) (n : Nat) (x : Word) :
    ∃ y, J (packed xs n x) (some (state (labelOf (atBit xs n)) ++ y)) := by
  obtain ⟨y,a⟩ := result xs n x
  have t := (init _).append a
  rw [runCode,← wrapping,← List.append_assoc (body xs),← List.append_assoc passOp,
    ← List.append_assoc cycle] at t
  have g := Control.as_input (p := passOp ++ (body xs ++ tailCode)) t
  have e := pack_append (I :: (passOp ++ (body xs ++ tailCode))) [] (seedWord ++ index (4*n) x)
  rw [List.append_nil] at e
  rw [e] at g
  refine ⟨y,?_⟩
  simp only [packed,List.cons_append,List.append_assoc,List.nil_append] at g ⊢
  exact g

theorem fifth (xs : List Bool) (n : Nat) (x : Word) :
    ∃ y, J (packed xs n x) (some y) ∧ y[4]? = some (if atBit xs n then O else I) := by
  obtain ⟨_,h⟩ := single xs n x
  refine ⟨_,h,?_⟩
  cases atBit xs n <;> rfl

theorem widths : ∀ b : Bool, (Formula.wire (block b)).length = 372 := by
  decide +kernel

/-- Two distinct tables of the same size differ at a query in range. -/
theorem distinguish (xs ys : List Bool) (hlen : xs.length = ys.length)
    (test : ∀ i, i < xs.length → (atBit xs i = true ↔ atBit ys i = true)) :
    xs = ys := by
  apply List.ext_getElem hlen
  intro i hi hj
  have t := test i hi
  rw [atBit,atBit,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] at t
  simp only [Option.getD_some] at t
  cases a : xs[i] <;> cases b : ys[i] <;> simp_all

/-- Every sufficient summary of the left tape alone is injective on
all tables of a given length. The observer on the right is unrestricted. -/
theorem injective {α : Type} (f : Word → α) (g : α → Word → Prop)
    (h : ∀ l r, g (f l) r ↔ HaltsFrom (TM.ofCode 4 2 3854597411) 0 (Tape.atL l r))
    (xs ys : List Bool) (hlen : xs.length = ys.length)
    (e : f (left xs) = f (left ys)) : xs = ys := by
  apply distinguish xs ys hlen
  intro i _
  have hx := (h (left xs) (right i [])).trans (machine xs i [])
  have hy := (h (left ys) (right i [])).trans (machine ys i [])
  rw [← hx,← hy,e]

end Decidability.M4N2.Gliders.Scan.T19.Power.Lookup
