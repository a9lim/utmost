import Universality.M7N3

/-!
# The same parity queue with three states and seven symbols

The head starts in A on the blank immediately before the input.
Symbols 1 and 2 hold ordinary bits, 4 and 3 hold integrated bits.
The direction is stored on the tape. A and B therefore do both sweeps.
A on blank adds one neutral integrated bit at the left turn and performs
the very same operation at the far end of an odd sample.

A nonempty queue xw is stored as w followed by 1. Its head x will be
discarded on either command. This one-bit displacement lets a sample
measure before popping, giving exactly the queue in `M7N3.next`.
Deleting from the empty queue reaches C on 0, sampling it reaches C on 6.

The register rotates one command per round trip. Every cycle with an
even number of deletes fits, and doubling any cycle suffices. The compiler
and RE-completeness proof are in `lean-upstream/Upstream/M3N7.lean`.
-/

namespace Utmost.M3N7

open List
open M7N3 (Queue next update token parity parity_append scan)

/-- Standard-format TM (3, 7): `4RB3RA4RB2LB1LA6RC5LA_2LC4RB3RA1LB2LA6RB5LA_---5LA5LA---1LA6RC---` -/
def machine : Utmost.TM 3 7 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨4, by omega⟩ .R ⟨1, by omega⟩
  | 0, 1 => .step ⟨3, by omega⟩ .R ⟨0, by omega⟩
  | 0, 2 => .step ⟨4, by omega⟩ .R ⟨1, by omega⟩
  | 0, 3 => .step ⟨2, by omega⟩ .L ⟨1, by omega⟩
  | 0, 4 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 0, 5 => .step ⟨6, by omega⟩ .R ⟨2, by omega⟩
  | 0, 6 => .step ⟨5, by omega⟩ .L ⟨0, by omega⟩
  | 1, 0 => .step ⟨2, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨4, by omega⟩ .R ⟨1, by omega⟩
  | 1, 2 => .step ⟨3, by omega⟩ .R ⟨0, by omega⟩
  | 1, 3 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 4 => .step ⟨2, by omega⟩ .L ⟨0, by omega⟩
  | 1, 5 => .step ⟨6, by omega⟩ .R ⟨1, by omega⟩
  | 1, 6 => .step ⟨5, by omega⟩ .L ⟨0, by omega⟩
  | 2, 0 => .halt
  | 2, 1 => .step ⟨5, by omega⟩ .L ⟨0, by omega⟩
  | 2, 2 => .step ⟨5, by omega⟩ .L ⟨0, by omega⟩
  | 2, 3 => .halt
  | 2, 4 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 2, 5 => .step ⟨6, by omega⟩ .R ⟨2, by omega⟩
  | 2, 6 => .halt
  | _, _ => .halt

abbrev Cells := List (Fin 7)
abbrev Word := List Bool

def digit (x : Bool) : Fin 7 := if x then 2 else 1
def raised (x : Bool) : Fin 7 := if x then 3 else 4

def bits (u : Word) : Cells := u.map digit
def ink (u : Word) : Cells := (u.map raised).reverse

def out (p : Bool) : Fin 3 := if p then 0 else 1
def back (p : Bool) : Fin 3 := if p then 1 else 0
def dispatch (b : Bool) : Fin 3 := if b then 2 else 1

abbrev right (q : Fin 3) (l r : Cells) : Config 3 7 := .running q (Tape.atR l r)
abbrev left (q : Fin 3) (l r : Cells) : Config 3 7 := .running q (Tape.atL l r)

theorem read (p x : Bool) : machine.trans (out p) (digit x) =
    .step (raised (p ^^ x)) .R (out (p ^^ x)) := by cases p <;> cases x <;> rfl

theorem difference (p x : Bool) : machine.trans (back p) (raised x) =
    .step (digit (x ^^ p)) .L (back x) := by cases p <;> cases x <;> rfl

theorem reset (p : Bool) : machine.trans (back p) 6 = .step 5 .L 0 := by cases p <;> rfl

/-! ## The two sweeps -/

def integrated (u : Word) := ink (scan false u).tail

theorem sweep (p : Bool) (u : Word) (l r : Cells) :
    Reaches machine (right (out p) l (bits u ++ r))
      (right (out (p ^^ parity u)) (ink (scan p u).tail ++ l) r) := by
  induction u generalizing p l with
  | nil => rw [parity,Bool.xor_false]; exact .refl ..
  | cons x u ih =>
    refine (Reaches.atR_right machine (read p x) l (bits u ++ r)).trans ?_
    have h := ih (p ^^ x) (raised (p ^^ x) :: l)
    rw [parity,← Bool.xor_assoc]
    have hs : (scan p (x :: u)).tail = (p ^^ x) :: (scan (p ^^ x) u).tail := by
      cases u <;> rfl
    rw [hs,ink,map_cons,reverse_cons,append_assoc]
    exact h

theorem integrate (u : Word) (l r : Cells) :
    Reaches machine (right 1 l (bits u ++ r))
      (right (out (parity u)) (integrated u ++ l) r) := by
  have h := sweep false u l r
  rw [Bool.false_xor] at h
  exact h

theorem undo (p k : Bool) (u : Word) (l r : Cells) :
    Reaches machine (left (back k) (ink (scan p u) ++ l) r)
      (left (back p) l (bits u ++ digit ((p ^^ parity u) ^^ k) :: r)) := by
  induction u generalizing p l with
  | nil =>
    rw [parity, Bool.xor_false]
    exact Reaches.atL_left machine (difference k p) l r
  | cons x u ih =>
    simp only [ink, bits, map_cons, scan, reverse_cons, append_assoc, cons_append,
      parity, ← Bool.xor_assoc]
    have h := Reaches.atL_left machine (difference (p ^^ x) p) l
      (bits u ++ digit (p ^^ x ^^ parity u ^^ k) :: r)
    rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor] at h
    exact (ih (p ^^ x) (raised p :: l)).trans h

/-- On the way back the carry is reset just after the word. -/
theorem restore (u : Word) (l r : Cells) :
    Reaches machine (left 0 (integrated u ++ 6 :: l) r)
      (left 0 l (5 :: (bits (u ++ [parity u]).tail ++ r))) := by
  cases u with
  | nil => exact Reaches.atL_left machine (reset false) l r
  | cons x u =>
    have h := undo x false u (6 :: l) r
    rw [Bool.xor_false] at h
    simp only [integrated, scan,tail_cons,Bool.false_xor,cons_append,parity,bits,
      map_append,map_singleton,append_assoc]
    exact h.trans (Reaches.atL_left machine (reset x) l _)

/-! ## The queue. The last 1 stores the first bit of either possible token. -/

def payload : Word → Word
  | [] => []
  | _ :: u => u ++ [true]

theorem payload_eq (w : Word) : payload w = (w ++ [true]).tail := by cases w <;> rfl

def extra : Bool → Word
  | false => [false,true]
  | true => [true,false,true]

theorem align (w : Word) :
    (w ++ [true]) ++ extra (parity (w ++ [true])) = (w ++ token (parity w)) ++ [true] := by
  rw [parity_append,append_assoc,append_assoc]
  cases parity w <;> rfl

/-- With even parity, the integrated word ends in a 4. On that symbol
the first difference can be taken by C as well as by A. -/
theorem undo_even (p : Bool) (u : Word) (l : Cells) (he : (p ^^ parity u) = false) :
    Reaches machine (left 2 (ink (scan p u) ++ l) [2])
      (left (back p) l (bits u ++ [1,2])) := by
  induction u generalizing p l with
  | nil =>
    rw [parity,Bool.xor_false] at he
    subst p
    exact Reaches.atL_left machine (q := 2) (a := 4) (w := 1) (q' := 0) rfl l [2]
  | cons x u ih =>
    rw [parity,← Bool.xor_assoc] at he
    simp only [ink,bits,map_cons,scan,reverse_cons,append_assoc,cons_append]
    have h := Reaches.atL_left machine (difference (p ^^ x) p) l (bits u ++ [1,2])
    rw [← Bool.xor_assoc,Bool.xor_self,Bool.false_xor] at h
    exact (ih (p ^^ x) (raised p :: l) he).trans h

/-- B turns on the blank, A first writes one more integrated zero.
In both cases C sees a 4 and starts the return sweep. -/
theorem close (x : Bool) (u : Word) (l : Cells) :
    Reaches machine (right (out (x ^^ parity u)) (ink (scan x u) ++ l) [])
      (left (back x) l (bits (u ++ extra (x ^^ parity u)))) := by
  have h := undo x false u l [1,2]
  rw [Bool.xor_false] at h
  generalize he : (x ^^ parity u) = a at h ⊢
  let z := ink (scan x u) ++ l
  rw [bits,map_append]
  cases a
  · exact (Reaches.atR_nil_left machine (q := 1) (w := 2) (q' := 2) rfl z).trans
      (undo_even x u l he)
  · exact (Reaches.atR_right machine (q := 0) (a := 0) (w := 4) (q' := 1) rfl z []).trans
      ((Reaches.atR_nil_left machine (q := 1) (w := 2) (q' := 2) rfl (4 :: z)).trans
        ((Reaches.atL_left machine (q := 2) (a := 4) (w := 1) (q' := 0) rfl z [2]).trans h))

theorem sample (w : Word) (l : Cells) :
    Reaches machine (right 1 (6 :: l) (bits (w ++ [true])))
      (left 0 l (5 :: bits (payload (w ++ token (parity w))))) := by
  rw [payload_eq,← align]
  generalize he : w ++ [true] = v
  cases v with
  | nil => simp at he
  | cons x v =>
    have h := integrate (x :: v) (6 :: l) []
    rw [append_nil,parity,integrated,scan,Bool.false_xor,tail_cons] at h
    rw [cons_append,tail_cons,parity]
    exact h.trans ((close x v (6 :: l)).trans (Reaches.atL_left machine (reset x) l _))

/-! ## The separators and the left turn -/

def gap (k : Nat) := replicate (k+1) (5 : Fin 7)

theorem cross (b : Bool) (k : Nat) (l r : Cells) :
    Reaches machine (right (out b) l (gap k ++ r))
      (right (dispatch b) (6 :: (replicate k 6 ++ l)) r) := by
  induction k generalizing r with
  | zero =>
    have h : machine.trans (out b) 5 = .step 6 .R (dispatch b) := by cases b <;> rfl
    exact Reaches.atR_right machine h l r
  | succ k ih =>
    have h : machine.trans (dispatch b) 5 = .step 6 .R (dispatch b) := by cases b <;> rfl
    rw [gap,replicate_succ' (n := k+1),append_assoc]
    exact (ih (5 :: r)).trans (Reaches.atR_right machine h _ r)

theorem return_gap (k : Nat) (l r : Cells) :
    Reaches machine (left 0 (replicate k 6 ++ l) r)
      (left 0 l (replicate k 5 ++ r)) := by
  induction k generalizing r with
  | zero => exact .refl ..
  | succ k ih =>
    rw [replicate_succ,replicate_succ',append_assoc]
    exact (Reaches.atL_left machine (reset false) _ r).trans (ih (5 :: r))

theorem consume (b x : Bool) (w : Word) (l : Cells) :
    Reaches machine (right (dispatch b) (6 :: l) (bits (payload (x :: w))))
      (left 0 l (gap b.toNat ++ bits (payload (update b w)))) := by
  cases b
  · exact sample w l
  · have hh : ∃ t, w ++ [true] = t :: payload w := by
      cases w with
      | nil => exact ⟨true,rfl⟩
      | cons y w => exact ⟨y,rfl⟩
    obtain ⟨t,ht⟩ := hh
    have h : machine.trans 2 (digit t) = .step 5 .L 0 := by cases t <;> rfl
    rw [payload,ht]
    exact (Reaches.atR_left machine h _ (bits (payload w))).trans
      (Reaches.atL_left machine (reset false) l _)

theorem run_queue (b x : Bool) (k : Nat) (w : Word) (l : Cells) :
    Reaches machine (right (out b) l (gap k ++ bits (payload (x :: w))))
      (left 0 l (gap (k+b.toNat) ++ bits (payload (update b w)))) := by
  have he : gap (k+b.toNat) = replicate k 5 ++ gap b.toNat := by
    rw [gap,gap, Nat.add_assoc,replicate_append_replicate]
  rw [he,append_assoc]
  exact (cross b k l _).trans ((consume b x w _).trans (return_gap k l _))

theorem halt_queue (b : Bool) (k : Nat) (l : Cells) :
    Halts machine (right (out b) l (gap k ++ [])) := by
  apply (cross b k l []).halts_of
  cases b
  · exact (Reaches.atR_nil_left machine (q := 1) (q' := 2) (w := 2) rfl _).halts_of ⟨1,rfl⟩
  · exact ⟨1,rfl⟩

theorem neutral (n : Nat) (r : Cells) :
    Reaches machine (right 1 [4] (replicate n 1 ++ 5 :: r))
      (right 1 (6 :: replicate (n+1) 4) r) := by
  have h := Reaches.sweepR machine 1 (replicate n 1)
    (all_replicate_of rfl n) [4] (5 :: r)
  rw [reverse_replicate,map_replicate,show machine.write 1 1 = 4 from rfl,← replicate_succ'] at h
  exact h.trans (Reaches.atR_right machine (q := 1) (a := 5) (w := 6) (q' := 1) rfl _ _)

theorem return_neutral (n : Nat) (r : Cells) :
    Reaches machine (left 0 (replicate n 4) r)
      (left 0 [] (replicate n 1 ++ r)) := by
  have h := Reaches.sweepL machine 0 (replicate n 4)
    (all_replicate_of rfl n) [] r
  rw [append_nil,reverse_replicate,map_replicate] at h
  exact h

/-! ## A round trip rotates the program -/

/-- The neutral prefix has n cells. The gap before the queue has k+1. -/
def word (n k : Nat) (u w : Word) : Cells :=
  replicate n 1 ++ 5 :: (bits u ++ (gap k ++ bits (payload w)))

def turn (n k : Nat) (u w : Word) := left 0 [] (word n k u w)

theorem start (n k : Nat) (u w : Word) :
    Reaches machine (step machine (turn n k u w))
      (right (out (parity u)) (integrated u ++ 6 :: replicate (n+1) 4)
        (gap k ++ bits (payload w))) := by
  have h := step_atR_right machine (q := 0) (a := 0) (w := 4) (q' := 1) rfl [] (word n k u w)
  exact (Reaches.of_eq h).trans ((neutral n _).trans (integrate u _ _))

theorem advance (n k : Nat) (u : Word) (x : Bool) (w : Word) :
    Opt.Reaches₁ machine.ostep (turn n k u (x :: w))
      (turn (n+1) (k+(parity u).toNat) (u ++ [parity u]).tail (update (parity u) w)) := by
  have h := (start n k u (x :: w)).trans
    ((run_queue (parity u) x k w _).trans
      ((restore u _ _).trans (return_neutral (n+1) _)))
  exact Opt.reaches₁_ostep machine (Reaches.iter_pos rfl h) rfl

theorem empty (n k : Nat) (u : Word) : Halts machine (turn n k u []) :=
  ((Reaches.of_step rfl).trans (start n k u [])).halts_of (halt_queue _ _ _)

/-- An even number of deletes allows the first command to be recovered
as the parity of the stored commands. -/
def atCommand (s : Queue) (c : Config 3 7) : Prop :=
  s.1 ≠ [] ∧ parity s.1 = false ∧ ∃ n k, c = turn n k s.1.tail s.2

theorem simulates : Opt.Simulates next machine.ostep atCommand where
  step := by
    rintro ⟨cs,w⟩ _ s' ⟨hn,hp,n,k,rfl⟩ hs
    cases cs with
    | nil => exact False.elim (hn rfl)
    | cons b bs =>
      cases w with
      | nil => contradiction
      | cons x w =>
        change (b ^^ parity bs) = false at hp
        have hb : parity bs = b := by cases b <;> simpa using hp
        have h := advance n k bs x w
        rw [hb] at h
        cases hs
        refine ⟨_,⟨by simp,?_,n+1,k+b.toNat,rfl⟩,h⟩
        simp [parity_append,parity,hb]
  stop := by
    rintro ⟨cs,w⟩ _ ⟨hn,_,n,k,rfl⟩ hs
    cases cs with
    | nil => exact False.elim (hn rfl)
    | cons b bs =>
      cases w with
      | nil => exact (halts_ostep_iff _ _).mpr (empty _ _ _)
      | cons => contradiction

def encode (cs w : Word) := (0 : Fin 7) :: word 0 0 cs.tail w

theorem halts_even_iff {cs : Word} (h : cs ≠ []) (hp : parity cs = false) (w : Word) :
    HaltsFrom machine 0 (Tape.ofList (encode cs w)) ↔ Opt.Halts next (cs,w) := by
  rw [HaltsFrom,← halts_ostep_iff]
  exact simulates.halts_iff (a := (cs,w)) ⟨h,hp,0,0,rfl⟩

/-- Two copies of a cycle produce the same command stream. -/
def doubled (s t : Queue) := t = (s.1 ++ s.1,s.2)

theorem repeat_program : Opt.Simulates next next doubled where
  step := by
    rintro ⟨cs,w⟩ _ s' rfl hs
    cases cs with
    | nil => contradiction
    | cons b bs =>
      cases w with
      | nil => contradiction
      | cons x w =>
        cases hs
        refine ⟨_,?_,.single rfl⟩
        simp [doubled,append_assoc]
  stop := by
    rintro ⟨cs,w⟩ _ rfl hs
    apply Opt.halts_now
    cases cs <;> cases w <;> first | rfl | contradiction

def input (cs w : Word) := encode (cs ++ cs) w

theorem halts_iff {cs : Word} (h : cs ≠ []) (w : Word) :
    HaltsFrom machine 0 (Tape.ofList (input cs w)) ↔ Opt.Halts next (cs,w) := by
  rw [input,halts_even_iff (by simp [h]) (by simp [parity_append])]
  exact repeat_program.halts_iff (a := (cs,w)) rfl

-- The first input exercises all eighteen moves and halts on C0.
-- The second reaches the empty sample C6.
set_option maxRecDepth 8192 in
example :
    let c := Config.running (m := 3) (n := 7) 0 (Tape.ofList [0,5,2,2,2,2,5,2])
    (run machine 96 c).isHalted = false ∧ (run machine 97 c).isHalted = true := by
  exact ⟨rfl,rfl⟩

set_option maxRecDepth 8192 in
example :
    let c := Config.running (m := 3) (n := 7) 0 (Tape.ofList [0,5,2,2,2,1,2,5,2])
    (run machine 106 c).isHalted = false ∧ (run machine 107 c).isHalted = true := by
  exact ⟨rfl,rfl⟩

end Utmost.M3N7
