import Decidability.M4N2.Gliders.T19M7.Control.T19Control

/-!
# Boolean formulas in a single call to J

A program on the right reads pairs 00 or 11. On the left each occurrence
is just one variable bit with a fixed neighboring zero. The variable
order and all intervening constant bits are fixed in either layout.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Formula

open Utmost Program Control

abbrev X := Fin 5

def rot (i : X) : X := [4,0,3,1,2].get i
def test (b : Bool) (i : X) : X := if b then rot i else i

def branch : Bool → Word
  | false => [I,I]
  | true => [O]

def pre : Word := expand (rotations [0,4]) ++ [I,I,O,O,I,O,I]
def post : Word := [O,I,I,I,O,O,I,O,I] ++ expand (rotations [2,6,1,5,2,6])

def passes (p x y : Word) : Bool :=
  match runPrefix 24 p x with
  | none => false
  | some w => decide (w = y ++ w.drop y.length)

theorem passed {p x y : Word} (h : passes p x y) : Sends p x y := by
  unfold passes at h
  cases a : runPrefix 24 p x with
  | none => rw [a] at h; contradiction
  | some w =>
    rw [a] at h
    exact sends 24 (w.drop y.length) (a.trans (congrArg some (of_decide_eq_true h)))

set_option maxRecDepth 15000 in
set_option maxHeartbeats 6000000 in
theorem choices : ∀ (b : Bool) (i : X),
    passes (pre ++ branch b ++ post) (state i.val) (state (test b i).val) := by
  decide +kernel

/-- Templates in tape order contain constant bits and pairs of the same input bit. -/
abbrev Template (α : Type) := List (Sum (Fin 2) α)

variable {α : Type}

def emit (v : α → Bool) : Template α → Word
  | [] => []
  | .inl b :: p => b :: emit v p
  | .inr a :: p => (if v a then [I,I] else [O,O]) ++ emit v p

theorem emit_append (v : α → Bool) (p q : Template α) :
    emit v (p ++ q) = emit v p ++ emit v q := by
  induction p with
  | nil => rfl
  | cons a p ih => cases a <;> simp only [List.cons_append,emit,ih,List.append_assoc]

def lit (w : Word) : Template α := w.map .inl

theorem emit_lit (v : α → Bool) (w : Word) : emit v (lit w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (List.cons a) ih

/-- Encode a left-to-right instruction list into the reversed bit format. -/
def wire : Word → Word
  | [] => []
  | b :: p => wire p ++ (if b = O then [I,I] else [O])

theorem wire_append (p q : Word) :
    wire (p ++ q) = wire q ++ wire p := by
  induction p with
  | nil => simp [wire]
  | cons b p ih => simp only [List.cons_append,wire,ih,List.append_assoc]

theorem pack_append (p q t : Word) :
    pack (p.reverse ++ q) t = wire p ++ pack q t := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    rw [List.reverse_cons,List.append_assoc,ih,wire,List.append_assoc]
    rcases bit b with rfl | rfl <;> rfl

/-- On the left 0 prepends one, and 10 runs J. Read from the head outward. -/
def stream : Word → Word
  | [] => []
  | b :: p => (if b = O then [I,O] else [O]) ++ stream p

theorem stream_append (p q : Word) :
    stream (p ++ q) = stream p ++ stream q := by
  induction p with
  | nil => rfl
  | cons b p ih => simp only [List.cons_append,stream,ih,List.append_assoc]

def valBit (b : Bool) : Fin 2 := if b then I else O

def load (v : α → Bool) : Template α → Word
  | [] => []
  | .inl b :: p => b :: load v p
  | .inr a :: p => valBit (v a) :: load v p

theorem load_append (v : α → Bool) (p q : Template α) :
    load v (p ++ q) = load v p ++ load v q := by
  induction p with
  | nil => rfl
  | cons a p ih => cases a <;> simp only [List.cons_append,load,ih]

theorem load_lit (v : α → Bool) (w : Word) : load v (lit w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (List.cons a) ih

theorem load_length (v : α → Bool) (p : Template α) :
    (load v p).length = p.length := by
  induction p with
  | nil => rfl
  | cons a p ih => cases a <;> simp only [load,List.length_cons,ih]

def Built (f : (α → Bool) → X → X) : Prop :=
  ∃ l r : Template α, ∀ v, ∃ p, emit v r = wire p ∧ load v l = stream p ∧
    ∀ i : X, Sends p (state i.val) (state (f v i).val)

theorem read (a : α) : Built (fun v => test (v a)) := by
  refine ⟨lit (stream pre) ++ [.inr a,.inl O] ++ lit (stream post),
    lit (wire post) ++ [.inr a] ++ lit (wire pre),fun v =>
    ⟨pre ++ branch (v a) ++ post,?_,?_,fun i => passed (choices (v a) i)⟩⟩
  · rw [emit_append,emit_append,emit_lit,emit_lit,wire_append,wire_append,
      List.append_assoc,emit,emit,List.append_nil]
    cases v a <;> rfl
  · rw [load_append,load_append,load_lit,load_lit,stream_append,stream_append,
      load,load,load]
    cases v a <;> rfl

def extend (f : X → X) (i : Control.S) : Control.S :=
  if h : i.val < 5 then ⟨(f ⟨i.val,h⟩).val,by omega⟩ else i

theorem constant (f : X → X) : Built (α := α) (fun _ => f) := by
  obtain ⟨p,h⟩ := all_maps (extend f)
  refine ⟨lit (stream p),lit (wire p),fun v => ⟨p,emit_lit v _,load_lit v _,fun i => ?_⟩⟩
  have t := h ⟨i.val,by omega⟩
  simpa only [extend,dif_pos i.isLt] using t

variable {f g : (α → Bool) → X → X}

theorem Built.thenDo (h : Built f) (k : Built g) :
    Built (fun v i => g v (f v i)) := by
  obtain ⟨r,l,h⟩ := h
  obtain ⟨s,m,k⟩ := k
  refine ⟨r ++ s,m ++ l,fun v => ?_⟩
  obtain ⟨p,e,x,a⟩ := h v
  obtain ⟨q,d,y,b⟩ := k v
  exact ⟨p ++ q,by rw [emit_append,e,d,wire_append],
    by rw [load_append,x,y,stream_append],fun i => (a i).thenDo (b (f v i))⟩

theorem Built.congr (h : Built f) (e : ∀ v i, f v i = g v i) : Built g :=
  (funext fun v => funext (e v) : f = g) ▸ h

/-- Conjugate the cycle to its inverse, then to the second operand of
the commutator. Finally conjugate the commutator back to rot. -/
def flip (i : X) : X := [0,4,3,2,1].get i
def k (i : X) : X := [0,2,1,4,3].get i
def j (i : X) : X := [1,0,3,2,4].get i
def inv (b : Bool) (i : X) := flip (test b (flip i))

theorem reverse : ∀ b i, rot (inv b i) = test (!b) i := by decide +kernel

theorem comm : ∀ a b i, j (k (inv b (k (inv a
    (k (test b (k (test a (j i))))))))) = test (a && b) i := by
  decide +kernel

variable {u v : (α → Bool) → Bool}

theorem Built.inverse (h : Built (fun t => test (u t))) :
    Built (fun t => inv (u t)) :=
  ((constant flip).thenDo h).thenDo (constant flip)

theorem negation (h : Built (fun t => test (u t))) :
    Built (fun t => test (!(u t))) :=
  (h.inverse.thenDo (constant rot)).congr fun t => reverse (u t)

theorem conjunction (h : Built (fun t => test (u t))) (g : Built (fun t => test (v t))) :
    Built (fun t => test (u t && v t)) := by
  have x := ((constant j).thenDo h).thenDo (constant k)
  have y := ((x.thenDo g).thenDo (constant k)).thenDo h.inverse
  have z := ((y.thenDo (constant k)).thenDo g.inverse).thenDo (constant k)
  exact (z.thenDo (constant j)).congr fun t => comm (u t) (v t)

inductive Expr (α : Type) where
  | var (a : α)
  | neg (x : Expr α)
  | and (x y : Expr α)

def eval (t : α → Bool) : Expr α → Bool
  | .var a => t a
  | .neg x => !(eval t x)
  | .and x y => eval t x && eval t y

theorem compile_expr (e : Expr α) : Built (fun t => test (eval t e)) := by
  induction e with
  | var a => exact read a
  | neg _ ih => exact negation ih
  | and _ _ h g => exact conjunction h g

def wrapTemplate (l : Template α) : Template α :=
  lit ([I] ++ wire back) ++ l ++ lit (wire (I :: back) ++ [O,I])

theorem wrap_eq (l : Template α) (t : α → Bool) (p x : Word)
    (h : emit t l = wire p) :
    emit t (wrapTemplate l) ++ x =
      I :: pack (I :: (back ++ p ++ back)).reverse x := by
  have eq := pack_append (I :: (back ++ p ++ back)) [] x
  rw [List.append_nil,show I :: (back ++ p ++ back) = (I :: back) ++ p ++ back by rfl,
    wire_append,wire_append] at eq
  rw [show I :: (back ++ p ++ back) = (I :: back) ++ p ++ back by rfl,eq]
  simp only [wrapTemplate,emit_append,emit_lit,h,List.append_assoc,List.singleton_append]
  rfl

/-- All assignments use one fixed template and all five states are processed
by the same input prefix. The unchanged suffix can be any finite word. -/
theorem one_call (e : Expr α) :
    ∃ l : Template α, ∀ t i, ∃ r, ∀ x,
      J (emit t l ++ (state (i : X).val ++ x))
        (some (state (test (eval t e) i).val ++ (r ++ x))) := by
  obtain ⟨_,l,h⟩ := compile_expr e
  refine ⟨wrapTemplate l,fun t i => ?_⟩
  obtain ⟨p,d,_,g⟩ := h t
  obtain ⟨r,k⟩ := wrap (g i) (by omega) (by omega)
  refine ⟨r,fun x => ?_⟩
  rw [wrap_eq l t p _ d]
  exact as_input (k x)

theorem signal : ∀ b, state (test b 2).val =
    I :: valBit b :: (state (test b 2).val).drop 2 := by decide +kernel

theorem output (e : Expr α) :
    ∃ l : Template α, ∀ t, ∃ r, ∀ x,
      J (emit t l ++ x) (some (I :: valBit (eval t e) :: (r ++ x))) := by
  obtain ⟨l,h⟩ := one_call e
  refine ⟨l ++ lit (state 2),fun t => ?_⟩
  obtain ⟨r,g⟩ := h t 2
  refine ⟨(state (test (eval t e) 2).val).drop 2 ++ r,fun x => ?_⟩
  have q := g x
  rw [signal] at q
  rw [emit_append,emit_lit,List.append_assoc,List.append_assoc]
  exact q

/-- The fourth bit of the result of the original crossing is the value. -/
theorem crossing (e : Expr α) :
    ∃ l : Template α, ∀ t, ∃ r, ∀ x,
      H (emit t l ++ x) (I :: I :: I :: valBit (eval t e) :: (r ++ x)) := by
  obtain ⟨l,h⟩ := output e
  refine ⟨.inl I :: .inl I :: l,fun t => ?_⟩
  obtain ⟨r,g⟩ := h t
  exact ⟨r,fun x => sound (g x)⟩

/-- The scan starts in B after a single transition from A. Two adjacent
zeros give exactly the crossing H, leaving the rest of the left tape alone. -/
theorem device {x y : Word} (h : H x y) (l : Word) :
    Reaches (table .t19) (A x (I :: O :: l)) (A y l) := by
  apply (oneA .t19 x (O :: l)).trans
  cases h with
  | a t => exact Reaches.trans (t.sound _) (zeroA _ _ _)
  | d t => exact Reaches.trans (t.sound _) (zeroD _ _ _)

abbrev detector (i : Nat) (w : Word) :=
  A (chunk 0 (state i ++ w)) [I,I,I]

theorem accept (w : Word) : Halts (table .t19) (detector 4 w) := ⟨17,rfl⟩

theorem reject (w : Word) : ¬ Halts (table .t19) (detector 0 w) := by
  obtain ⟨r,h⟩ := cycle_acts 0 (by decide)
  have f := h w
  unfold cycle at f
  cases f with
  | call j a =>
    cases a with
    | push a =>
      cases a
      have u : H _ _ := sound j
      have v : Run (chunk 0 (state 0 ++ w)) (.a (state 1 ++ (r ++ w))) := by
        cases u with
        | a g => exact g
        | d g =>
          obtain ⟨n,t,_,p⟩ := d_form g
          change (put I 7 (O :: ((state 0).drop 6 ++ w)) = _ ∧ _) ∨
            put I 7 (O :: ((state 0).drop 6 ++ w)) = _ at p
          rcases p with ⟨p,_⟩ | p
          · exact (ones_nil_ne _ _ _ p).elim
          · have e := (ones_eq p).1
            exfalso
            omega
      have d : Reaches (table .t19) (detector 0 w)
          (A (state 1 ++ (r ++ w)) [I,I]) :=
        (oneA .t19 _ _).trans (v.sound _)
      obtain ⟨n,g⟩ := d
      intro q
      have t := halts_of_halts_run _ n _ q
      rw [g] at t
      exact escape .t19 (I :: O :: O :: O :: O :: I :: ((state 1).drop 3 ++ (r ++ w)))
        (halts_of_halts_run _ 11 _ t)

theorem detect (b : Bool) (w : Word) :
    Halts (table .t19) (detector (test b 0).val w) ↔ b = true := by
  cases b
  · exact ⟨fun h => (reject w h).elim,by intro h; contradiction⟩
  · exact ⟨fun _ => rfl,fun _ => accept w⟩

theorem halts_iff {c d : Config 4 2} (h : Reaches (table .t19) c d) :
    Halts (table .t19) c ↔ Halts (table .t19) d := by
  refine ⟨?_,h.halts_of⟩
  obtain ⟨k,rfl⟩ := h
  exact halts_of_halts_run _ k _

/-- Fixed left context 1110 in tape order, a one under the head, and the
template on the right. Every suffix gives the same answer. -/
theorem machine (e : Expr α) :
    ∃ l : Template α, ∀ t x,
      HaltsFrom (TM.ofCode 4 2 3854597411) 0 ⟨[O,I,I,I],I,emit t l ++ x⟩ ↔
        eval t e = true := by
  obtain ⟨l,h⟩ := one_call e
  refine ⟨.inl I :: .inl I :: (l ++ lit (state 0)),fun t x => ?_⟩
  obtain ⟨r,g⟩ := h t 0
  have a : H _ _ := sound (g x)
  have d := device a [I,I,I]
  have eq : TM.ofCode 4 2 3854597411 = table .t19 := by
    change TM.ofCode 4 2 (code .t19) = _
    rw [← code_eq,TM.ofCode_code]
  rw [eq,emit,emit,emit_append,emit_lit,List.cons_append,List.cons_append,List.append_assoc]
  exact (halts_iff d).trans (detect (eval t e) (r ++ x))

/-- Execute straight from the left tape. The right tape stores the two
leading ones followed by the current word. -/
theorem placement {p x y : Word} (h : Acts p x y) (l : Word) :
    Reaches (table .t19) (A (chunk 0 x) (stream p ++ l)) (A (chunk 0 y) l) := by
  induction h with
  | nil => exact .refl _ _
  | push a ih => exact (zeroA .t19 _ _).trans ih
  | call j a ih => exact (device (sound j) _).trans ih

def init (l x : Word) : Tape 2 :=
  ⟨O :: O :: (l ++ [I,I,I]), I, chunk 0 (state 6 ++ x)⟩

theorem signal_iff {p : Word} {b : Bool}
    (a : Sends p (state 0) (state (test b 0).val)) (x : Word) :
    HaltsFrom (TM.ofCode 4 2 3854597411) 0 (init (stream p) x) ↔ b = true := by
  obtain ⟨r,h⟩ := (cycle_acts 6 (by decide)).thenDo a
  have t := placement (h x) [I,I,I]
  rw [stream_append,List.append_assoc] at t
  change HaltsFrom (TM.ofCode 4 2 (code .t19)) 0 _ ↔ _
  rw [← code_eq,TM.ofCode_code]
  exact (halts_iff t).trans (detect b (r ++ x))

/-- The left layout uses one cell per input occurrence. The head bit and
the entire right half of the tape are independent of the formula. -/
theorem left_machine (e : Expr α) :
    ∃ l : Template α, ∀ t x,
      HaltsFrom (TM.ofCode 4 2 3854597411) 0 (init (load t l) x) ↔
        eval t e = true := by
  obtain ⟨l,_,h⟩ := compile_expr e
  refine ⟨l,fun t x => ?_⟩
  obtain ⟨p,_,d,a⟩ := h t
  rw [d]
  exact signal_iff (a 0) x

end Decidability.M4N2.Gliders.Scan.T19.Power.Formula
