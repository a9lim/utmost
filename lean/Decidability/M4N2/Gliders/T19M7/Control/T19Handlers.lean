import Decidability.M4N2.Gliders.T19M7.Control.T19Counter

/-!
# Underflow can run a program and return

Store a list of programs on the right, one for each possible underflow.
Each handler runs on a zero counter and may itself invoke further handlers.
The machine resumes the interrupted program at its next instruction.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Handlers

open Utmost Control Formula Row Counter

abbrev Prog := List Op
abbrev Library := List Prog

inductive Runs : Prog → Nat → Library → Nat → Library → Prop
  | nil (n hs) : Runs [] n hs n hs
  | up {p n hs k ts} : Runs p (n+1) hs k ts → Runs (.up :: p) n hs k ts
  | down {p n hs k ts} : Runs p n hs k ts → Runs (.down :: p) (n+1) hs k ts
  | onZero {q hs m us p n ts} :
      Runs q 0 hs m us → Runs p m us n ts → Runs (.down :: p) 0 (q :: hs) n ts

-- The final T0 of action 0 is supplied by the single-call wrapper.
def close : Word := [O,I,I,O,I,I,O,I,O,O,I,O,I]
theorem close_eq : close ++ [O,I] = action 0 := rfl

def handler (q : Word) (x : Word) := pre (q ++ close) ++ (mark ++ x)
def supply : Library → Word
  | [] => [I]
  | q :: hs => handler (Counter.code q) (supply hs)

variable {p q : Prog} {hs ts us : Library} {m n k : Nat} {x y z a b : Word}

theorem unique (h : Acts a x y) (t : Acts a x z) : y = z := by
  induction h with
  | nil => cases t; rfl
  | push _ k => cases t with | push g => exact k g
  | call j _ k =>
    cases t with
    | call g r => cases Space.unique j g; exact k r

theorem init (x : Word) : J (mark ++ x) (some (header ++ x)) := by
  have t := terminal x
  cases t with
  | call j v => cases v; exact j

theorem required (h : Live.Success (handler a x)) :
    ∃ z, Acts a (header ++ x) z := by
  obtain ⟨_,_,j,t,_⟩ := (enclosed _ _).mp h
  cases Space.unique j (init x)
  obtain ⟨z,g,_⟩ := t.parts
  exact ⟨_,g⟩

theorem invoke (h : Acts a (header ++ x) (header ++ y)) :
    J (handler a x) (some (header ++ (record 0 ++ y))) := by
  have c := store 0 y
  rw [← close_eq] at c
  obtain ⟨v,u,d⟩ := c.parts
  cases d with
  | call j k =>
    cases k with
    | push g =>
      cases g
      have e := (h.append u).rev (w := mark ++ x) (q := []) (init x)
      rw [List.append_nil] at e
      have r : handler a x = I :: Program.pack (a ++ close).reverse (mark ++ x) := by
        have b := pack_append (a ++ close) [] (mark ++ x)
        rw [List.append_nil] at b
        rw [handler,Row.pre,List.cons_append,List.append_assoc,b]
        rfl
      rw [r,Program.compile]
      exact ⟨_,.inr ⟨_,e,.cons j (.nil _)⟩,rfl⟩

theorem invoke_through (h : Acts a (header ++ x) (header ++ y)) (xs : Row) :
    Acts [O] (records xs ++ handler a x) (data xs (record 0 ++ y)) := by
  induction xs with
  | nil => exact .call (invoke h) (.nil _)
  | cons b xs ih =>
    rw [records_cons,List.append_assoc,data,records_cons,List.append_assoc]
    exact Replay.peel_ok 100 (readRecord b) (ih.append (store b _))

/-- The subroutine can be any script that restores the header. -/
theorem service (h : Acts a (header ++ x) (header ++ y)) (xs : Row) :
    Acts sweep (data xs (handler a x)) (data (1 :: 2 :: xs) (record 0 ++ y)) := by
  rw [data,data,records_cons,records_cons,List.append_assoc,List.append_assoc]
  exact Replay.peel_ok 200 readHeader
    ((invoke_through h xs).append ((store 2 _).append (store 1 _)))

/-- The successful path through a handler must execute the subroutine. -/
theorem demands (xs : Row) (t : Acts sweep (data xs (handler a x)) z) :
    ∃ y, Acts a (header ++ x) y :=
  required (must xs t)

def segment : List Row → Library → Word
  | [], hs => supply hs
  | r :: rs, hs => cell ++ (records r ++ segment rs hs)

def rep (xs : Row) (rs : List Row) (hs : Library) := data xs (segment rs hs)

theorem increment (xs : Row) (rs : List Row) (hs : Library) :
    Acts inc (rep xs rs hs) (rep [] (xs :: rs) hs) := write _

theorem decrement (xs ys : Row) (rs : List Row) (hs : Library) :
    Acts sweep (rep xs (ys :: rs) hs) (rep (drop xs ys) rs hs) := by
  have t := erase xs (records ys ++ segment rs hs)
  have e : records (xs ++ (2 :: ys)) = records xs ++ (record 2 ++ records ys) :=
    List.flatMap_append
  rw [rep,rep,data,data,drop,records_cons,records_cons,e]
  simp only [data,records_cons,List.append_assoc] at t ⊢
  exact t

def joined (xs ys : Row) := 1 :: 2 :: (xs ++ (0 :: ys))

theorem resume (xs ys : Row) (rs : List Row)
    (h : Acts (Counter.code q) (rep [] [] hs) (rep ys rs us)) :
    Acts sweep (rep xs [] (q :: hs)) (rep (joined xs ys) rs us) := by
  have a := service (x := supply hs) (y := records ys ++ segment rs us) h xs
  have e : records (xs ++ (0 :: ys)) = records xs ++ (record 0 ++ records ys) :=
    List.flatMap_append
  rw [rep,rep,data,data,joined,records_cons,records_cons,e]
  simp only [data,records_cons,List.append_assoc] at a ⊢
  exact a

theorem sound (h : Runs p n hs k ts) (xs : Row) (rs : List Row) (e : rs.length = n) :
    ∃ ys ss, ss.length = k ∧ Acts (Counter.code p) (rep xs rs hs) (rep ys ss ts) := by
  induction h generalizing xs rs with
  | nil => exact ⟨_,_,e,.nil _⟩
  | up _ ih =>
    obtain ⟨ys,ss,d,t⟩ := ih [] (xs :: rs) (by rw [List.length_cons,e])
    exact ⟨_,_,d,(increment _ _ _).append t⟩
  | down _ ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      obtain ⟨ys,ss,d,t⟩ := ih (drop xs r) rs (Nat.succ.inj e)
      exact ⟨_,_,d,(decrement _ _ _ _).append t⟩
  | onZero _ _ ih it =>
    cases rs with
    | cons => contradiction
    | nil =>
      obtain ⟨zs,us,c,t⟩ := ih [] [] rfl
      obtain ⟨ys,ss,d,v⟩ := it (joined xs zs) us c
      exact ⟨_,_,d,(resume _ _ _ t).append v⟩

theorem complete (n : Nat) (hs : Library) (le : hs.length ≤ n)
    (p : Prog) (xs : Row) (rs : List Row)
    (h : Acts (Counter.code p) (rep xs rs hs) y) :
    ∃ ys ss ts, Runs p rs.length hs ss.length ts ∧ ts.length ≤ hs.length ∧ y = rep ys ss ts := by
  induction n using Nat.strongRecOn generalizing hs p xs rs y with
  | _ n ih =>
    induction p generalizing hs xs rs y with
    | nil =>
      cases h
      exact ⟨_,_,_,.nil _ _,Nat.le_refl _,rfl⟩
    | cons b p it =>
      change Acts (block b ++ Counter.code p) _ _ at h
      obtain ⟨z,a,t⟩ := h.parts
      cases b with
      | up =>
        cases unique a (increment xs rs hs)
        obtain ⟨_,_,_,d,g,rfl⟩ := it hs le [] (xs :: rs) t
        exact ⟨_,_,_,.up d,g,rfl⟩
      | down =>
        cases rs with
        | cons r rs =>
          cases unique a (decrement xs r rs hs)
          obtain ⟨_,_,_,d,g,rfl⟩ := it hs le (drop xs r) rs t
          exact ⟨_,_,_,.down d,g,rfl⟩
        | nil =>
          cases hs with
          | nil => exact (blocked (must xs a)).elim
          | cons q hs =>
            rw [List.length_cons] at le
            obtain ⟨v,u⟩ := demands (a := Counter.code q) (x := supply hs) xs a
            obtain ⟨zs,us,bs,d,g,rfl⟩ := ih hs.length le hs (Nat.le_refl _) q [] [] u
            cases unique a (resume (q := q) (hs := hs) xs zs us u)
            obtain ⟨ys,ss,ts,r,c,rfl⟩ := it bs (by omega) (joined xs zs) us t
            exact ⟨_,_,_,.onZero d r,by rw [List.length_cons]; omega,rfl⟩

def Finishes (p : Prog) (hs : Library) := ∃ n ts, Runs p 0 hs n ts

def input (p : Prog) (hs : Library) : Tape 2 :=
  Tape.atL (stream (Counter.code p) ++ [I,I,I]) (chunk 0 (header ++ supply hs))

theorem machine (p : Prog) (hs : Library) :
    HaltsFrom (TM.ofCode 4 2 3854597411) 0 (input p hs) ↔ Finishes p hs := by
  rw [← show Live.M = TM.ofCode 4 2 3854597411 from Live.machine_eq.symm]
  constructor
  · intro h
    obtain ⟨_,t⟩ := essential (p := Counter.code p) (x := rep [] [] hs) (l := [I,I,I]) h
    obtain ⟨_,_,_,d,_⟩ := complete _ hs (Nat.le_refl _) p [] [] t
    exact ⟨_,_,d⟩
  · rintro ⟨_,_,r⟩
    obtain ⟨_,_,_,a⟩ := sound r [] [] rfl
    exact (placement a [I,I,I]).halts_of (accepted _ _)

theorem single (p : Prog) (hs : Library) :
    Live.Success (Row.pre (Counter.code p) ++ (mark ++ supply hs)) ↔ Finishes p hs := by
  rw [enclosed]
  constructor
  · rintro ⟨_,x,h,t,g⟩
    cases Space.unique h (init (supply hs))
    obtain ⟨_,_,_,d,_⟩ := complete _ hs (Nat.le_refl _) p [] [] t
    exact ⟨_,_,d⟩
  · rintro ⟨_,_,r⟩
    obtain ⟨ys,ts,_,a⟩ := sound r [] [] rfl
    exact ⟨_,_,init _,a,_,J.zero 2 ([O,O,O,I,O,O,O,I,O,O,O,I,O] ++
      (records ys ++ segment ts _))⟩

/-! ## Exact amount of information needed to decide the compiled family -/

def need : Prog → Nat → Nat
  | [], k => k
  | .up :: t, k => (need t k) - 1
  | .down :: t, k => need t k + 1

def covered : Library → Nat → Prop
  | [], k => k = 0
  | _ :: _, 0 => True
  | q :: hs, k+1 => covered hs (need q k)

theorem covered_zero (hs : Library) : covered hs 0 := by
  cases hs with
  | nil => rfl
  | cons => trivial

theorem transfer (r : Runs p n hs m ts) (k : Nat) :
    covered hs (need p k - n) ↔ covered ts (k - m) := by
  induction r generalizing k with
  | nil => rfl
  | @up p n hs m ts r ih =>
    rw [need,Nat.sub_sub,Nat.add_comm 1]
    exact ih k
  | down r ih =>
    rw [need,Nat.succ_sub_succ_eq_sub]
    exact ih k
  | @onZero q hs m us p n ts r a ih it =>
    rw [need,Nat.sub_zero,covered]
    exact (ih (need p k)).trans (it k)

theorem consumed (r : Runs p n hs m ts) : ts.length ≤ hs.length := by
  induction r with
  | nil => exact Nat.le_refl _
  | up _ ih | down _ ih => exact ih
  | onZero _ _ ih it => rw [List.length_cons]; omega

theorem run_of_covered (d : Nat) (hs : Library) (le : hs.length ≤ d)
    (p : Prog) (n k : Nat) (h : covered hs (need p k - n)) :
    ∃ m ts, Runs p n hs m ts := by
  induction d using Nat.strongRecOn generalizing hs p n k with
  | _ d ih =>
    induction p generalizing hs n k with
    | nil => exact ⟨_,_,.nil _ _⟩
    | cons b p it =>
      cases b with
      | up =>
        rw [need,Nat.sub_sub,Nat.add_comm 1] at h
        obtain ⟨_,_,a⟩ := it hs le (n+1) k h
        exact ⟨_,_,.up a⟩
      | down =>
        cases n with
        | succ n =>
          rw [need,Nat.succ_sub_succ_eq_sub] at h
          obtain ⟨_,_,a⟩ := it hs le n k h
          exact ⟨_,_,.down a⟩
        | zero =>
          rw [need,Nat.sub_zero] at h
          cases hs with
          | nil => rw [covered] at h; contradiction
          | cons q hs =>
            rw [List.length_cons] at le
            rw [covered] at h
            obtain ⟨m,us,a⟩ := ih hs.length le hs (Nat.le_refl _) q 0 (need p k) h
            have u := consumed a
            have g := (transfer a (need p k)).mp h
            obtain ⟨_,_,t⟩ := it us (by omega) m k g
            exact ⟨_,_,.onZero a t⟩

theorem criterion (p : Prog) (hs : Library) :
    Finishes p hs ↔ covered hs (need p 0) := by
  constructor
  · rintro ⟨_,_,r⟩
    exact (transfer r 0).mpr (by rw [Nat.zero_sub]; exact covered_zero _)
  · intro h
    exact run_of_covered _ hs (Nat.le_refl _) p 0 0 h

def checkAux : Library → Nat → Bool
  | [], k => k == 0
  | _ :: _, 0 => true
  | q :: hs, k+1 => checkAux hs (need q k)

def check (p : Prog) (hs : Library) := checkAux hs (need p 0)

theorem check_ok (p : Prog) (hs : Library) :
    check p hs = true ↔ HaltsFrom (TM.ofCode 4 2 3854597411) 0 (input p hs) := by
  have t : ∀ (ps : Library) (k : Nat), checkAux ps k = true ↔ covered ps k := by
    intro ps
    induction ps with
    | nil => intro k; simp only [checkAux,covered,beq_iff_eq]
    | cons q ps ih =>
      intro k
      cases k with
      | zero => exact ⟨fun _ => trivial,fun _ => rfl⟩
      | succ k => exact ih (need q k)
  rw [machine,criterion,check,t]

def stepNeed (k : Nat) : Op → Nat
  | .up => k - 1
  | .down => k + 1

theorem one_pass (p : Prog) (k : Nat) :
    need p k = p.reverse.foldl stepNeed k := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    rw [List.reverse_cons,List.foldl_append,← ih]
    cases b <;> rfl

theorem nested : check [.down,.down,.down] [[.down,.up],[.up,.up]] = true ∧
    check [.down,.down,.down] [[.down,.up]] = false := by decide +kernel

end Decidability.M4N2.Gliders.Scan.T19.Power.Handlers
