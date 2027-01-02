import Decidability.M4N2.Gliders.T19M7.Words.T19Program

/-!
# T19 on adjacent differences

With initial bit 1 and final blank 0 the differences have odd weight.
The rules for T operate directly on these words.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Difference

open Utmost

def changeBit (a b : Fin 2) := if a = b then O else I

def edges : Fin 2 → Word → Word
  | b, [] => [b]
  | b, i :: t => changeBit b i :: edges i t

abbrev e := edges I

def parity : Word → Fin 2
  | [] => O
  | i :: t => changeBit i (parity t)

def toggle : Word → Word
  | [] => [I]
  | i :: t => changeBit I i :: t

variable {b c : Fin 2} {w x y u v : Word} {z : Option Word} {n : Nat}

theorem cancel (b c : Fin 2) : changeBit (changeBit b c) c = b := by
  rcases bit b with rfl | rfl <;> rcases bit c with rfl | rfl <;> rfl

theorem parity_edges (b : Fin 2) (t : Word) : parity (edges b t) = b := by
  induction t generalizing b with
  | nil => rcases bit b with rfl | rfl <;> rfl
  | cons i t ih => rw [edges,parity,ih,cancel]

theorem edges_inj (h : edges b w = edges c x) : w = x := by
  induction w generalizing b c x with
  | nil =>
    cases x with
    | nil => rfl
    | cons i x => cases x <;> simp [edges] at h
  | cons j w ih =>
    cases x with
    | nil => cases w <;> simp [edges] at h
    | cons i x =>
      have t := (List.cons.inj h).2
      have g : j = i := by
        rw [← parity_edges j w,t,parity_edges]
      rw [g, ih t]

theorem read (q : parity x = b) : x = [] ∨ ∃ w, x = edges b w := by
  subst b
  induction x with
  | nil => exact .inl rfl
  | cons i x ih =>
    rcases ih with rfl | ⟨w,h⟩
    · exact .inr ⟨[],by rcases bit i with rfl | rfl <;> rfl⟩
    · exact .inr ⟨parity x :: w,by rw [edges,parity,cancel,← h]⟩

theorem parity_put (i : Nat) (x : Word) : parity (put O i x) = parity x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [put,parity,ih]
    rcases bit (parity x) with h | h <;> rw [h] <;> rfl

theorem repeatBit (i : Nat) (b : Fin 2) (x : Word) :
    edges b (put b i x) = put O i (edges b x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [put,edges,ih]
    rcases bit b with rfl | rfl <;> rfl

theorem toggle_edges (w : Word) : toggle (edges O w) = e w := by
  cases w with
  | nil => rfl
  | cons i w => rcases bit i with rfl | rfl <;> rfl

abbrev argT (r s : Nat) (x : Word) : Word :=
  put O (2*r+1) (I :: gap s x)

abbrev baseT (r : Nat) (u : Word) : Word :=
  I :: odd r (toggle u)

theorem e_arg (r s : Nat) (v : Word) :
    e (arg r s v) = argT r s (e v) := by
  rw [Program.arg_form, e,repeatBit]
  change put O (2*r+1) (I :: edges O (put O s (I :: v))) = _
  rw [repeatBit]
  rfl

theorem e_base (r : Nat) (v : Word) :
    e (even r v) = I :: odd r (e v) := by
  change I :: edges O (put O (2*r+1) (I :: v)) = _
  rw [repeatBit]
  rfl

mutual
  inductive T : Word → Option Word → Prop where
    | even (r : Nat) (u : Word) : T (gap (2*r) u) (some (baseT r u))
    | last (r s : Nat) : T (put O (2*r+1) (I :: put O s [])) none
    | wall : T [O,I,O,I,I] none
    | inner {v : Word} (r s : Nat) : T v none → T (argT r s v) none
    | call {v y : Word} {z : Option Word} (r s : Nat) : T v (some y) → Repeat (r+1) (put O s y) z →
        T (argT r s v) (z.map (List.cons O))

  inductive Repeat : Nat → Word → Option Word → Prop where
    | nil (x : Word) : Repeat 0 x (some x)
    | halt {x : Word} (n : Nat) : T x none → Repeat (n+1) x none
    | cons {x y : Word} {z : Option Word} {n : Nat} : T x (some y) → Repeat n y z → Repeat (n+1) x z
end

theorem encode (j : J w z) : T (e w) (z.map e) := by
  refine J.rec (motive_1 := fun w z _ => T (e w) (z.map e))
    (motive_2 := fun n w z _ => Repeat n (e w) (z.map e)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ j
  · intro r
    rw [Option.map_some,e_base,e,repeatBit]
    exact .even r []
  · intro r t
    rw [Option.map_some,e_base,e,repeatBit]
    have h := T.even r (edges O t)
    rw [baseT,toggle_edges] at h
    exact h
  · intro r s
    rw [put_end,← put,e,repeatBit]
    cases s with
    | zero => exact .last r 0
    | succ s =>
      change T (put O _ (I :: edges O (put O s []))) none
      rw [repeatBit,edges,put_end]
      exact .last r (s+1)
  · exact .wall
  · intro v r s _ ih
    rw [e_arg]
    exact .inner r s ih
  · intro v y z r s _ _ a it
    rw [e_arg]
    rw [e,repeatBit] at it
    cases z <;> exact .call r s a it
  · intro x
    exact .nil _
  · intro x n _ ih
    exact .halt n ih
  · intro x y z n _ _ h it
    exact .cons h it

theorem e_last (r s : Nat) :
    e (put I (2*r) (I :: put O s [])) = put O (2*r+1) (I :: put O s []) := by
  rw [put_end,← put,e,repeatBit]
  cases s with
  | zero => rfl
  | succ s =>
    change put O _ (I :: edges O (put O s [])) = _
    rw [repeatBit,edges,put_end]
    rfl

theorem parity_gap (r : Nat) (u : Word) (q : parity (gap r u) = I) :
    parity u = O := by
  rw [gap,parity_put,parity] at q
  rcases bit (parity u) with a | a
  · exact a
  rw [a] at q
  contradiction

theorem parity_arg (r s : Nat) (u : Word) (q : parity (argT r s u) = I) :
    parity u = I := by
  rw [argT,parity_put,parity,gap,parity_put,parity] at q
  rcases bit (parity u) with a | a
  · rw [a] at q; contradiction
  exact a

theorem decode (h : T x z) (q : parity x = I) :
    ∃ v a, x = e v ∧ z = a.map e ∧ J v a := by
  refine T.rec (motive_1 := fun x z _ => parity x = I →
      ∃ v a, x = e v ∧ z = a.map e ∧ J v a)
    (motive_2 := fun n x z _ => parity x = I →
      ∃ v a, x = e v ∧ z = a.map e ∧ Many n v a) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h q
  · intro r u p
    rcases read (parity_gap (2*r) u p) with rfl | ⟨w,rfl⟩
    · refine ⟨_,_,?_,?_,.eof r⟩
      · rw [e,repeatBit]; rfl
      · rw [Option.map_some,e_base]; rfl
    · refine ⟨_,_,?_,?_,.zero r w⟩
      · rw [e,repeatBit]; rfl
      · rw [Option.map_some,e_base,baseT,toggle_edges]
  · intro r s _
    exact ⟨_,_,(e_last r s).symm,rfl,.last r s⟩
  · exact fun _ => ⟨_,_,rfl,rfl,.wall⟩
  · intro v r s _ ih p
    obtain ⟨w,b,rfl,a,j⟩ := ih (parity_arg _ _ _ p)
    cases b with
    | none => exact ⟨_,_,(e_arg _ _ _).symm,rfl,.inner r s j⟩
    | some => contradiction
  · intro v y z r s _ _ a it p
    obtain ⟨w,b,rfl,l,j⟩ := a (parity_arg _ _ _ p)
    cases b with
    | none => contradiction
    | some u =>
      cases l
      obtain ⟨m,c,eq,rfl,g⟩ := it (by rw [parity_put,parity_edges])
      have em : put I s u = m := edges_inj
        (show e (put I s u) = e m by rw [e,repeatBit]; exact eq)
      subst m
      refine ⟨_,_,(e_arg _ _ _).symm,?_,.call r s j g⟩
      cases c <;> rfl
  · intro x p
    rcases read p with rfl | ⟨w,rfl⟩
    · contradiction
    exact ⟨_,_,rfl,rfl,.nil w⟩
  · intro x n _ ih p
    obtain ⟨w,b,rfl,a,j⟩ := ih p
    cases b with
    | none => exact ⟨_,_,rfl,rfl,.halt n j⟩
    | some => contradiction
  · intro x y z n _ _ a it p
    obtain ⟨w,b,rfl,l,j⟩ := a p
    cases b with
    | none => contradiction
    | some u =>
      cases l
      obtain ⟨m,c,eq,rfl,g⟩ := it (parity_edges _ _)
      have := edges_inj eq
      subst m
      exact ⟨_,_,rfl,rfl,.cons j g⟩

theorem conjugate (w : Word) (z : Option Word) :
    T (e w) z ↔ ∃ a, J w a ∧ z = a.map e := by
  constructor
  · intro h
    obtain ⟨v,a,g,f,j⟩ := decode h (parity_edges _ _)
    have := edges_inj g
    subst v
    exact ⟨a,j,f⟩
  · rintro ⟨a,h,rfl⟩
    exact encode h

def TotalT : Prop := ∀ w, parity w = I → ∃ z, T w z

theorem totalT_iff : TotalT ↔ Total .t19 := by
  rw [← total_iff]
  constructor
  · intro h w
    obtain ⟨_,q⟩ := h (e w) (parity_edges _ _)
    obtain ⟨_,j,_⟩ := (conjugate _ _).mp q
    exact ⟨_,j⟩
  · intro h w p
    rcases read p with rfl | ⟨v,rfl⟩
    · contradiction
    obtain ⟨_,j⟩ := h v
    exact ⟨_,encode j⟩

theorem decided_of_T (h : TotalT) :
    MachineDecidedBy (TM.ofCode 4 2 3854597411) (decider (totalT_iff.mp h)) :=
  code_decided _

/-- A nonempty string of blocks B(i) = 0^(2i) 11. -/
abbrev pairBlock (i : Nat) (w : Word) : Word := gap (2*i) (I :: w)

inductive Data : Word → Prop where
  | one (i : Nat) : Data (pairBlock i [])
  | cons (i : Nat) {w : Word} : Data w → Data (pairBlock i w)

/-- A(r,s) = 0^(2r+1) 1 0^s 1. The test language is
A* A(r,1) 01 B+ with arbitrary parameters on each block. -/
inductive Test : Word → Prop where
  | core (r : Nat) {w : Word} : Data w → Test (argT r 1 (O :: I :: w))
  | front (r s : Nat) {w : Word} : Test w → Test (argT r s w)

theorem data_parity (h : Data w) : parity w = O := by
  induction h with
  | one i => rw [pairBlock,gap,parity_put]; rfl
  | cons i _ ih => rw [pairBlock,gap,parity_put,parity,parity,ih]; rfl

theorem test_parity (h : Test w) : parity w = I := by
  induction h with
  | core i d =>
    rw [argT,parity_put,parity,gap,parity_put,parity,parity,parity,data_parity d]; rfl
  | front i j _ ih =>
    rw [argT,parity_put,parity,gap,parity_put,parity,ih]; rfl

theorem odd_edges (i : Nat) (w : Word) :
    e (odd i w) = I :: gap (2*i) (e w) := by
  change I :: edges O (put O (2*i) (I :: w)) = _
  rw [repeatBit]
  rfl

theorem data (h : Odds w) (i : Nat) :
    ∃ t, e (odd i w) = I :: t ∧ Data t := by
  induction h generalizing i with
  | nil => exact ⟨_,odd_edges _ _,.one i⟩
  | cons k _ ih =>
    obtain ⟨v,q,d⟩ := ih k
    rw [odd_edges,q]
    exact ⟨_,rfl,.cons i d⟩

theorem Test.shift (h : Test w) : Test (O :: O :: w) := by
  cases h with
  | core r d =>
    have h := Test.core (r+1) d
    rw [argT,Nat.mul_succ] at h
    exact h
  | front r s t =>
    have h := Test.front (r+1) s t
    rw [argT,Nat.mul_succ] at h
    exact h

theorem Test.block (h : Test (e (I :: w))) (k : Nat) :
    Test (e (I :: put O k (I :: I :: w))) := by
  cases k with
  | zero => exact h.shift
  | succ k =>
    change Test (O :: I :: edges O (put O k (I :: I :: w)))
    rw [repeatBit]
    exact .front 0 k h

theorem Test.blocks (h : Test (e (I :: w))) (s : List Nat) :
    Test (e (I :: Program.blocks s w)) := by
  induction s generalizing w with
  | nil => exact h
  | cons k s ih => exact ih (h.block k)

theorem test (s : List Nat) (c : Nat) (h : Odds w) :
    Test (e (I :: Program.blocks s (O :: O :: I :: I :: odd c w))) := by
  apply Test.blocks
  obtain ⟨t,a,d⟩ := data h c
  change Test (O :: I :: O :: I :: O :: e (odd c w))
  rw [a]
  exact .core 0 d

def Check : Prop := ∀ w, Test w → ∃ z, T w z

theorem check_iff : Check ↔ Total .t19 := by
  constructor
  · intro h
    apply Program.restricted_iff.mp
    intro s c w hw
    obtain ⟨_,q⟩ := h _ (test s c hw)
    obtain ⟨_,j,_⟩ := (conjugate _ _).mp q
    exact ⟨_,j⟩
  · exact fun h w hw => totalT_iff.mpr h w (test_parity hw)

theorem decided_of_check (h : Check) :
    MachineDecidedBy (TM.ofCode 4 2 3854597411) (decider (check_iff.mp h)) :=
  code_decided _

/-- On words beginning in 10 each further call inserts two ones. -/
theorem insert (r : Nat) (v : Word) :
    Repeat r (I :: O :: v) (some (I :: O :: put I (2*r) v)) := by
  induction r generalizing v with
  | zero => exact .nil _
  | succ r ih =>
    rw [Nat.mul_succ,put_add]
    exact .cons (.even 0 (O :: v)) (ih (I :: I :: v))

abbrev answer (v : Word) := O :: I :: O :: v

abbrev push (r s : Nat) (v : Word) := put I (2*r) (put O (2*s+2) (I :: I :: v))

/-- The suffix 01 B_j v returns an answer starting in 010. -/
theorem seed (j : Nat) (v : Word) :
    T (O :: I :: pairBlock j v)
      (some (answer (put O (2*j) (I :: I :: I :: toggle v)))) :=
  .call 0 (2*j) (.even 0 v) (.cons (.even j (O :: I :: toggle v)) (.nil _))

/-- An odd second parameter appends a block to the front of the data. -/
theorem push_rule (r s : Nat) (h : T x (some (answer v))) :
    T (argT r (2*s+1) x) (some (answer (push r s v))) := by
  have p := T.even (s+1) (O :: v)
  rw [Nat.mul_succ] at p
  have g : put O (2*s+1) (answer v) = gap (2*s+2) (O :: v) := by
    rw [answer,put_end]
    rfl
  rw [← g] at p
  exact .call r (2*s+1) h
    (.cons p (insert r (put O (2*s+2) (I :: I :: v))))

theorem core_value (r j : Nat) (v : Word) :
    T (argT r 1 (O :: I :: pairBlock j v))
      (some (answer (push r 0 (put O (2*j) (I :: I :: I :: toggle v))))) :=
  push_rule r 0 (seed j v)

end Decidability.M4N2.Gliders.Scan.T19.Power.Difference
