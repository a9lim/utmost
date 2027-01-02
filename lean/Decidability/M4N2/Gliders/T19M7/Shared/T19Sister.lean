import Decidability.M4N2.Gliders.T19M7.Control.T19Fence
import Decidability.M4N2.Gliders.M7.Tests

/-!
# The T19 finite prefix evaluator inside M7

Complement the word. M7's J after a leading zero is T19's J with no
implicit blanks. M7 can then drop that leading bit and repeat.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Sister

open Utmost Control
open Decidability.M4N2.CDScan (zeros ones)

def neg (i : Fin 2) : Fin 2 := if i = O then I else O
def flip (w : Word) := w.map neg
def frame (w : Word) := O :: flip w
abbrev inner := CDScan.J .turn
abbrev outer := CDScan.R .turn
abbrev times := CDScan.Power .turn

variable {m n i j r s : Nat} {w x y z u v t : Word}

theorem flip_i (n : Nat) (w : Word) : flip (put I n w) = zeros n (flip w) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (O :: ·) ih
theorem flip_o (n : Nat) (w : Word) : flip (put O n w) = ones n (flip w) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (I :: ·) ih
theorem flip_twice (w : Word) : flip (flip w) = w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rcases bit i with rfl | rfl <;> exact congrArg _ ih

theorem shift (n : Nat) (w : Word) : zeros n (frame w) = frame (put I n w) := by
  rw [frame,frame,flip_i]
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (O :: ·) ih

theorem f_even (r : Nat) (w : Word) :
    frame (put I (2*r) (O :: w)) = zeros (2*r+1) (I :: flip w) := by
  rw [frame,flip_i]
  rfl

theorem f_odd (r s : Nat) (w : Word) :
    frame (arg r s w) = zeros (2*r+2) (I :: ones s (frame w)) := by
  rw [frame,Program.arg_form,flip_i]
  change zeros (2*r+2) (I :: flip (put O s (I :: w))) = _
  rw [flip_o]
  rfl

theorem allzero (n : Nat) : runLength I (put I n []) = none := by
  induction n with
  | zero => rfl
  | succ n ih => simp [runLength,put,ih]

theorem no_end (n : Nat) (g : inner (zeros n []) y) : False := by
  have a : ∀ k j x, zeros k [] ≠ zeros j (I :: x) := by
    intro k
    induction k with
    | zero => intro j x; cases j <;> simp [zeros]
    | succ k ih =>
      intro j x
      cases j with
      | zero => simp [zeros,CDScan.O,I]
      | succ j => intro e; exact ih j x (List.cons.inj e).2
  generalize e : zeros n [] = v at g
  cases g with
  | odd => exact a _ _ _ e
  | even p =>
    obtain ⟨_,_,u⟩ := CDScan.domain p
    exact a _ _ _ (e.trans u)

def Compiles (n : Nat) := ∀ w y : Word, w.length ≤ n →
  (inner (frame w) y ↔ ∃ z, prefixJ n w = some z ∧ y = frame z)

theorem power (a : Compiles n) (w y : Word) (k : Nat)
    (h : w.length + 2*k ≤ n+2) :
    times k (frame w) y ↔ ∃ z, repeatCall (prefixJ n) k w = some z ∧ y = frame z := by
  induction k generalizing w with
  | zero =>
    constructor
    · intro t; cases t; exact ⟨_,rfl,rfl⟩
    · rintro ⟨_,q,rfl⟩; cases q; exact .refl
  | succ k ih =>
    rw [repeatCall]
    constructor
    · intro t
      cases t with
      | more g f =>
        obtain ⟨z,p,rfl⟩ := (a _ _ (by omega)).mp g
        have d := Space.prefix_cost _ p
        rw [p,Option.bind_some]
        exact (ih z (by omega)).mp f
    · rintro ⟨z,q,rfl⟩
      cases e : prefixJ n w with
      | none => rw [e] at q; contradiction
      | some v =>
        have d := Space.prefix_cost _ e
        rw [e,Option.bind_some] at q
        exact .more ((a w _ (by omega)).mpr ⟨v,e,rfl⟩)
          ((ih v (by omega)).mpr ⟨z,q,rfl⟩)

theorem unroll (n r s : Nat) (w y : Word) (p : prefixJ (n+1) (arg r s w) = some y) :
    ∃ b z, prefixJ n w = some b ∧ repeatCall (prefixJ n) (r+1) (put I s b) = some z ∧
      y = I :: z := by
  rw [Program.arg_form,prefixJ,Space.read_all (show I ≠ O by decide)] at p
  simp only [Option.bind_eq_bind,Option.bind_some,show (2*r+1)%2 ≠ 0 by omega,if_false,
    gap,Space.read_all (show O ≠ I by decide),show (2*r+1)/2=r by omega] at p
  cases h : prefixJ n w with
  | none => rw [h] at p; contradiction
  | some b =>
    rw [h,Option.bind_some] at p
    cases t : repeatCall (prefixJ n) (r+1) (put I s b) with
    | none => rw [t] at p; contradiction
    | some z =>
      rw [t] at p
      cases p
      exact ⟨_,_,rfl,t,rfl⟩

theorem nested (a : Compiles n) (r s : Nat) (w y : Word)
    (e : (arg r s w).length ≤ n+1) :
    inner (frame (arg r s w)) y ↔
      ∃ z, prefixJ (n+1) (arg r s w) = some z ∧ y = frame z := by
  rw [f_odd]
  simp only [arg,chunk,length_put,List.length_cons] at e
  have cap (b : Word) (h : prefixJ n w = some b) :
      (put I s b).length + 2*(r+1) ≤ n+2 := by
    have := Space.prefix_cost _ h
    rw [length_put]
    omega
  constructor
  · intro g
    obtain ⟨v,f,rfl⟩ := M7.inner_power (k := r+1) g
    cases f with
    | more p u =>
      obtain ⟨b,h,rfl⟩ := M7.strip_ones s p
      obtain ⟨z,t,rfl⟩ := (a w b (by omega)).mp h
      rw [shift] at u
      obtain ⟨x,q,rfl⟩ := (power a _ _ (r+1) (cap _ t)).mp u
      exact ⟨_,Space.odd_run t q,rfl⟩
  · rintro ⟨z,t,rfl⟩
    obtain ⟨b,v,h,q,rfl⟩ := unroll _ _ _ _ _ t
    have p := ((a w _ (by omega)).mpr ⟨_,h,rfl⟩).shift s
    rw [shift] at p
    have g := (power a _ _ (r+1) (cap _ h)).mpr ⟨_,q,rfl⟩
    exact (show times (r+2) _ _ from .more p g).inner

theorem even_base (r n : Nat) (w y : Word) :
    inner (frame (put I (2*r) (O :: w))) y ↔
      ∃ z, prefixJ (n+1) (put I (2*r) (O :: w)) = some z ∧ y = frame z := by
  rw [f_even,Space.even_run]
  have g : inner (zeros (2*r+1) (I :: flip w)) (frame (even r w)) := by
    rw [frame,even,gap,flip_o]
    exact .odd r _
  exact ⟨fun h => ⟨_,rfl,M7.dest (.one h) (.one g)⟩,by rintro ⟨_,e,rfl⟩; cases e; exact g⟩

theorem zero_run (n : Nat) : runLength O (put O n []) = none := by
  induction n with
  | zero => rfl
  | succ n ih => simp [runLength,put,ih]

theorem missing (r s n : Nat) (y : Word) :
    inner (frame (put I (2*r+1) (O :: put O s []))) y ↔
      ∃ z, prefixJ (n+1) (put I (2*r+1) (O :: put O s [])) = some z ∧ y = frame z := by
  constructor
  · intro g
    rw [frame,flip_i] at g
    change inner (zeros (2*r+2) (I :: flip (put O s []))) y at g
    rw [flip_o] at g
    obtain ⟨_,f,_⟩ := M7.inner_power (k := r+1) g
    cases f with
    | more p _ =>
      obtain ⟨_,h,_⟩ := M7.strip_ones s p
      exact (no_end 0 h).elim
  · rintro ⟨z,t,rfl⟩
    rw [prefixJ,Space.read_all (show I ≠ O by decide)] at t
    simp only [Option.bind_eq_bind,Option.bind_some,show (2*r+1)%2 ≠ 0 by omega,if_false,
      zero_run] at t
    contradiction

theorem compiles (n : Nat) : Compiles n := by
  induction n with
  | zero =>
    intro w y h
    cases w with
    | nil =>
      exact ⟨fun g => (no_end 1 g).elim,by rintro ⟨_,e,_⟩; contradiction⟩
    | cons => rw [List.length_cons] at h; exfalso; omega
  | succ n ih =>
    intro w y h
    rcases leading w with ⟨i,rfl⟩ | ⟨i,t,rfl⟩
    · rw [frame,flip_i]
      constructor
      · intro g; exact (no_end (i+1) g).elim
      · rintro ⟨_,e,_⟩; rw [prefixJ,allzero] at e; contradiction
    rcases natCases i with ⟨r,rfl⟩ | ⟨r,rfl⟩
    · exact even_base _ _ _ _
    rcases Scan.split t with ⟨s,rfl⟩ | ⟨s,v,rfl⟩
    · exact missing _ _ _ _
    rw [← Program.arg_form] at h ⊢
    exact nested ih _ _ _ _ h

theorem bridge (w y : Word) :
    inner (frame w) y ↔ ∃ z, Space.probe w 0 = some z ∧ y = frame z := by
  rw [Space.probe,put,List.append_nil]
  exact compiles _ _ _ (by omega)

theorem loop (w y : Word) :
    outer (frame w) y ↔ ∃ z, Space.probe w 0 = some (I :: z) ∧ y = frame z := by
  constructor
  · intro p
    obtain ⟨z,t,h⟩ := (bridge _ _).mp (.even p)
    have e : y = flip z := (List.cons.inj h).2
    obtain ⟨k,b,u,r⟩ := CDScan.shape p
    cases z with
    | nil => cases k <;> cases (r.symm.trans e)
    | cons i z =>
      rcases bit i with rfl | rfl
      · cases k <;> cases (r.symm.trans e)
      · exact ⟨_,t,e⟩
  · rintro ⟨z,t,rfl⟩
    have a := (bridge _ _).mpr ⟨_,t,rfl⟩
    generalize d : frame w = v at a ⊢
    generalize e : frame (I :: z) = u at a
    cases a with
    | odd k x =>
      rw [CDScan.lead] at e
      cases e
    | even p =>
      have q : O :: frame z = _ := e
      cases q
      exact p

def next (w : Word) := do
  let i :: z ← Space.probe w 0 | none
  if i = I then some z else none

theorem next_iff (w z : Word) : next w = some z ↔ outer (frame w) (frame z) := by
  have inj : ∀ a b, frame a = frame b → a = b := by
    intro a b h
    have d := congrArg flip (List.cons.inj h).2
    rw [flip_twice,flip_twice] at d
    exact d
  rw [loop,next]
  cases h : Space.probe w 0 with
  | none => simp
  | some t =>
    cases t with
    | nil => simp
    | cons i t =>
      rcases bit i with rfl | rfl
      · simp [O,I]
      · simp only [Option.bind_eq_bind,Option.bind_some,if_true,Option.some.injEq,
          List.cons.injEq,true_and,exists_eq_left']
        exact ⟨fun h => h ▸ rfl,fun h => (inj _ _ h).symm⟩

abbrev machine := CDScan.machine .turn
abbrev M := TM.ofCode 4 2 255486813

theorem machine_eq : M = machine := by rw [M,← CDScan.codeM7,TM.ofCode_code]
def input (w : Word) : Tape 2 := ⟨[I],I,flip w⟩
def site (w : Word) := CDScan.wall (frame w)

theorem begin (w : Word) :
    Reaches machine (.running 0 (input w)) (site w) := ⟨4,rfl⟩

theorem motion (t : Space.probe w 0 = some (I :: x)) :
    Reaches machine (site w) (site x) :=
  ((loop _ _).mpr ⟨x,t,rfl⟩).sound (by decide)

theorem exitOdd (n : Nat) (w : Word) :
    Halts machine (CDScan.wall (zeros (2*n+1) (I :: w))) :=
  Reaches.halts_of ((Reaches.of_step (show
    step machine (CDScan.wall (zeros (2*n+1) (I :: w))) =
      CDScan.scan (zeros (2*n+1) (I :: w)) [I] from rfl)).trans
        ((CDScan.odd_eval .turn n w).sound [I])) ⟨3,rfl⟩

theorem halt (t : Space.probe w 0 = some (O :: x)) : Halts machine (site w) := by
  have a := (bridge _ _).mpr ⟨_,t,rfl⟩
  generalize d : frame w = v at a
  generalize e : frame (O :: x) = u at a
  cases a with
  | odd k u => rw [site,d]; exact exitOdd k _
  | even p =>
    have g : outer v (flip (O :: x)) := by
      cases (List.cons.inj e).2
      exact p
    have q := (loop _ _).mp (d.symm ▸ g)
    obtain ⟨_,b,_⟩ := q
    rw [t] at b
    contradiction

/-- A scan that fails to return escapes by walking right into fresh blanks.
This uses the termination argument of CDScan.totalN, keeping the exact exit. -/
def Sweep (x l : Word) := ∃ v, Reaches machine (CDScan.scan x l) (CDScan.scan [] v)

theorem sweep_or_eval (n : Nat) (x l : Word) (e : x.length < n) :
    Sweep x l ∨ ∃ t, CDScan.Eval .turn x t := by
  induction n generalizing x l with
  | zero => exfalso; omega
  | succ n ih =>
    match x with
    | [] => exact .inl ⟨_,.refl _ _⟩
    | i :: x =>
      rcases bit i with rfl | rfl
      · match x with
        | [] => exact .inl ⟨I :: O :: l,2,rfl⟩
        | j :: x =>
          change x.length+2 < n+1 at e
          rcases bit j with rfl | rfl
          · rcases ih x (CDScan.T l) (by omega) with ⟨_,p⟩ | ⟨t,f⟩
            · exact .inl ⟨_,(CDScan.pair _ _ _).trans p⟩
            have next : ∀ y, CDScan.Resume .turn t y →
                Sweep (CDScan.P x) l ∨ ∃ u, CDScan.Eval .turn (CDScan.P x) u := by
              intro y p
              have le := p.size.trans f.size
              rcases ih y (I :: l) (by omega) with ⟨_,h⟩ | ⟨_,h⟩
              · exact .inl ⟨_,(CDScan.pair _ _ _).trans
                  ((f.sound _).trans ((CDScan.resume p _).trans h))⟩
              · exact .inr ⟨_,.call f p h⟩
            cases t with
            | a => exact .inr ⟨_,.pass f⟩
            | b => exact next _ (.onB (by decide))
            | c => exact next _ .onC
          · exact .inr ⟨_,.hit⟩
      · rcases ih x (I :: l) (by rw [List.length_cons] at e; omega) with ⟨_,g⟩ | ⟨_,p⟩
        · exact .inl ⟨_,(CDScan.one _ _ _).trans g⟩
        · exact .inr ⟨_,.one p⟩

theorem failure (h : Space.probe w 0 = none) (l : Word) : Sweep (frame w) l := by
  rcases sweep_or_eval _ (frame w) l (Nat.lt_succ_self _) with g | ⟨t,r⟩
  · exact g
  have a : ∃ v, CDScan.Resume .turn (CDScan.push .turn t) v := by
    cases t with
    | a => exact ⟨_,.onB (by decide)⟩
    | b => exact ⟨_,.onC⟩
    | c => exact ⟨_,.onC⟩
  obtain ⟨_,q⟩ := a
  obtain ⟨z,e,_⟩ := (bridge _ _).mp ((r.recipe (by decide)).inner (by decide) q)
  rw [h] at e
  contradiction

theorem escape (h : Space.probe w 0 = none) : ¬ Halts machine (site w) := by
  obtain ⟨u,n,g⟩ := failure h [I]
  intro v
  have a : Utmost.run machine (n+1) (site w) = CDScan.scan [] u := g
  have t := halts_of_halts_run _ (n+1) _ v
  rw [a] at t
  exact CDScan.walks .turn u t

theorem grows (h : Space.probe w 0 = some (I :: x)) : x.length = w.length+1 := by
  rw [Space.probe,put,List.append_nil] at h
  have f := Space.prefix_cost _ h
  rw [List.length_cons] at f
  omega

inductive Accepts : Word → Prop where
  | halt {w v : Word} : Space.probe w 0 = some (O :: v) → Accepts w
  | again {w v : Word} : Space.probe w 0 = some (I :: v) → Accepts v → Accepts w

theorem complete (h : Accepts w) : Halts machine (site w) := by
  induction h with
  | halt e => exact halt e
  | again a _ ih => exact (motion a).halts_of ih

theorem sound (n : Nat) (w : Word) (h : (Utmost.run machine n (site w)).isHalted = true) :
    Accepts w := by
  induction n using Nat.strongRecOn generalizing w with
  | _ n ih =>
    cases a : Space.probe w 0 with
    | none => exact (escape a ⟨_,h⟩).elim
    | some z =>
      cases z with
      | nil =>
        rw [Space.probe,put,List.append_nil] at a
        have d := Space.prefix_cost _ a
        rw [List.length_nil] at d
        exfalso; omega
      | cons i z =>
        rcases bit i with rfl | rfl
        · exact .halt a
        obtain ⟨k,g⟩ := motion a
        have pos : 0 < k := by
          cases k with
          | succ => omega
          | zero =>
            have e : frame w = frame z := congrArg (fun c : Config 4 2 =>
              match c with
              | .running _ t => t.right.drop 1
              | .halted _ => []) g
            have f := congrArg List.length (List.cons.inj e).2
            simp only [flip,List.length_map] at f
            have := grows a
            omega
        have b : k ≤ n := by
          by_cases p : k ≤ n
          · exact p
          rw [show k = n+(k-n) by omega,run_add] at g
          cases r : Utmost.run machine n (site w) with
          | running => rw [r] at h; contradiction
          | halted => rw [r,run_halted] at g; contradiction
        rw [show n = k+(n-k) by omega,run_add,g] at h
        exact .again a (ih (n-k) (by omega) z h)

theorem physical (w : Word) : HaltsFrom M 0 (input w) ↔ Accepts w := by
  rw [machine_eq]
  change Halts machine (.running 0 (input w)) ↔ Accepts w
  constructor
  · intro h
    obtain ⟨n,t⟩ := halts_of_halts_run _ 4 _ h
    exact sound n _ t
  · exact fun a => (begin w).halts_of (complete a)

/-! ## Exactly the general M7 decision problem -/

def Oracle (f : Word → Bool) := ∀ w, f w = true ↔ Accepts w

def guard (f : Word → Bool) : Word → Bool
  | [] => false
  | i :: x => i == O && !(f (flip x))

variable {f : Word → Bool}

theorem frame_flip (u : Word) : frame (flip u) = O :: u := by rw [frame,flip_twice]

theorem guard_sound (g : Oracle f) : CDScan.Sound .turn (guard f) := by
  intro x e h
  cases x with
  | nil => contradiction
  | cons i x =>
    simp only [guard,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at e
    obtain ⟨rfl,a⟩ := e
    rw [← frame_flip x] at h
    obtain ⟨n,t⟩ := h
    have d := (g _).mpr (sound n (flip x) t)
    rw [d] at a
    contradiction

theorem on_yes (h : Accepts w) (g : CDScan.Test) :
    Acc (CDScan.Next .turn g) (frame w) := by
  induction h with
  | halt t =>
    constructor
    intro y a
    obtain ⟨_,q,_⟩ := (loop _ _).mp ((CDScan.r_iff (by decide)).mpr a.2)
    rw [t] at q
    cases q
  | again t _ ih =>
    constructor
    intro y a
    obtain ⟨_,q,rfl⟩ := (loop _ _).mp ((CDScan.r_iff (by decide)).mpr a.2)
    rw [t] at q
    cases q
    exact ih

theorem remaining (g : Oracle f) : CDScan.Remaining .turn (guard f) := by
  intro x
  constructor
  intro y a
  obtain ⟨k,n,v,rfl⟩ := CDScan.shape ((CDScan.r_iff (by decide)).mpr a.2)
  have cut (w : Word) : Acc (CDScan.Next .turn (guard f)) (O :: w) := by
    cases h : f (flip w) with
    | true => rw [← frame_flip w]; exact on_yes ((g _).mp h) _
    | false =>
      constructor
      intro y p
      have q := p.1
      rw [guard,h] at q
      exact (Bool.false_ne_true q.symm).elim
  cases k <;> exact cut _

def decideWith (g : Oracle f) := CDScan.decideWith (remaining g)

theorem decided (g : Oracle f) : MachineDecidedBy M (decideWith g) :=
  CDScan.decidedM7 (remaining g) (guard_sound g)

def fromMachine (d : Fin 4 → Tape 2 → Bool) (w : Word) := d 0 (input w)
theorem oracle_of_decided {d} (h : MachineDecidedBy M d) : Oracle (fromMachine d) := by
  intro w
  rw [fromMachine,h,physical]

/-! ## A single three-bit adapter for any prefix program returning R₀ or R₄ -/

def wrap (x : Word) := I :: O :: I :: x

theorem call (h : Space.probe w 0 = some y) (a : Space.probe y 0 = some z) :
    Space.probe (wrap w) 0 = some (I :: z) := by
  rw [Space.probe,put,List.append_nil] at h a ⊢
  have g := Space.prefix_cost _ h
  have v := Space.enough h (w.length+2) (by omega)
  have f := Space.enough a (w.length+2) (by omega)
  exact Space.odd_run (n := w.length+2) (s := 0) (r := 0) v (by rw [repeatCall,put,f]; rfl)

theorem local_call {n : Nat} (h : prefixJ n w = some y) (x : Word) :
    Space.probe (w ++ x) 0 = some (y ++ x) := by
  have t := prefix_ok _ h x
  have e := Space.prefix_cost _ h
  have a : (y ++ x).length = (w ++ x).length + 2 + 0 := by
    simp only [List.length_append]
    omega
  have b := Space.padded t a (Nat.le_refl 0)
  rw [Nat.sub_self,put,List.append_nil] at b
  exact b

def no : Word := [I,O,O,O,O,I,O,O,O,I,O,O,O,I,O,I,O,I,I,I]
def yes : Word := [O,O,O,O,O,O,I,O,O,O,I,O,O,O,I,O,O]
theorem zero (x : Word) : Space.probe (state 0 ++ x) 0 = some (no ++ x) :=
  local_call (n := 24) (by decide +kernel) x
theorem four (x : Word) : Space.probe (state 4 ++ x) 0 = some (yes ++ x) :=
  local_call (n := 24) (by decide +kernel) x

theorem key (x : Word) : frame (no ++ x) =
    M7.key 1 (O :: I :: O :: O :: O :: flip x) := rfl

theorem exit_yes (x : Word) : Halts machine (site (yes ++ x)) :=
  exitOdd 0 _

theorem gate (b : Bool)
    (h : Space.probe w 0 = some (state (if b then 4 else 0) ++ x)) :
    HaltsFrom M 0 (input (wrap w)) ↔ b = true := by
  rw [machine_eq]
  change Halts machine (.running 0 (input (wrap w))) ↔ _
  cases b with
  | false =>
    have p := (begin _).trans (motion (call h (zero x)))
    obtain ⟨n,d⟩ := p
    refine ⟨fun a => ?_,by intro e; contradiction⟩
    have t := halts_of_halts_run _ n _ a
    rw [d,site,key] at t
    exact (M7.forever _ _ t).elim
  | true =>
    exact ⟨fun _ => rfl,fun _ =>
      ((begin _).trans (motion (call h (four x)))).halts_of (exit_yes x)⟩

theorem fifo (s : FIFO.State) (cs : List FIFO.Command) (x : Word) :
    HaltsFrom M 0 (input (wrap (FIFO.packed s cs x))) ↔
      FIFO.acceptState (FIFO.runProgram s cs) = true := by
  obtain ⟨y,h⟩ := FIFO.single s cs x
  obtain ⟨v,q,_⟩ := Fence.no_extra s cs x
  have a := prefix_ok _ q []
  rw [put,List.append_nil,List.append_nil,List.append_nil] at a
  rw [Space.unique a h] at q
  exact gate _ q

end Decidability.M4N2.Gliders.Scan.T19.Power.Sister
