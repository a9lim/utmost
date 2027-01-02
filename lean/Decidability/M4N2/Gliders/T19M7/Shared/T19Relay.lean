import Decidability.M4N2.Gliders.T19M7.Shared.T19Common

/-!
# Probing T19 with two fixed M7 prefixes

The two inputs differ by just one extra 0 in T19 coordinates.
One of them reports an ordinary return, if any, with no increase
in the required right padding. M7 accepts the reporting prefix
after just one restart.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Relay

open Utmost Control Live

variable {p w x y z u v t : Word} {n i k : Nat} {b : Bool}

def header (b : Bool) :=
  Common.seed 1 0 (if b then [I,O,O,O,I] else [I,O,O,I])

def wrap (b : Bool) (x : Word) := header b ++ x

def code : Word := [I,I,O,I,I,I,I,O,O,I,O,I]
def rest (b : Bool) := if b then I :: O :: code else O :: code

def mark : Word := [I,I,I,I,I,I,I,O,O,O,O,I,O,O,O,I,O,I]

theorem reduce : ∀ b : Bool, Replay.peel 32 [O] (header b) = some (O :: rest b) :=
  by decide +kernel

theorem submit (b : Bool) (x y : Word) :
    J (wrap b x) (some y) ↔ Acts (O :: rest b) x y := by
  constructor
  · intro j
    exact Row.peel_back _ (reduce b) (.call j (.nil _))
  · intro a
    have g := Replay.peel_ok _ (reduce b) a
    cases g with
    | call h t => cases t; exact h

theorem finalPart (x : Word) : Acts code (O :: O :: x) (mark ++ x) :=
  run_ok (show runPrefix 20 code [O,O] = some mark from by decide +kernel) x

theorem hasZero (h : J x (some y)) : ∃ k t, y = put I k (O :: t) := by
  suffices q : ∀ x b, J x b → ∀ y, b = some y → ∃ k t, y = put I k (O :: t) from
    q x _ h _ rfl
  intro x b a
  refine J.rec (motive_1 := fun _ b _ => ∀ y, b = some y → ∃ k t, y = put I k (O :: t))
    (motive_2 := fun n _ b _ => ∀ y, b = some y → 0 < n → ∃ k t, y = put I k (O :: t))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a
  · intro r y e; cases e; exact ⟨0,_,rfl⟩
  · intro r t y e; cases e; exact ⟨0,_,rfl⟩
  · intro _ _ _ e; contradiction
  · intro _ e; contradiction
  · intro _ _ _ _ _ _ e; contradiction
  · intro _ _ z _ _ _ _ _ ih y e
    cases z with
    | none => contradiction
    | some z =>
      cases e
      obtain ⟨k,t,rfl⟩ := ih _ rfl (by omega)
      exact ⟨k+1,t,rfl⟩
  · intro _ _ _ d; exact (Nat.lt_irrefl _ d).elim
  · intro _ _ _ _ _ e; contradiction
  · intro _ _ z n _ a ih it y e _
    cases n with
    | zero =>
      cases a
      cases e
      exact ih _ rfl
    | succ n => exact it _ e (by omega)

def cost : Word → Nat
  | [] => 0
  | a :: p => (if a = O then 2 else 1) + cost p

theorem lower (h : Acts p x y) : x.length + cost p ≤ y.length := by
  induction h with
  | nil => exact Nat.le_refl _
  | push a ih =>
    rw [cost,if_neg (by decide : I ≠ O)]
    rw [List.length_cons] at ih
    omega
  | call j a ih =>
    obtain ⟨i,e,_⟩ := Space.one j _ rfl
    rw [cost,if_pos rfl]
    omega

theorem within (h : J (wrap b x) (some y)) (e : y.length ≤ (wrap b x).length + 2 + k) :
    ∃ z, J x (some z) ∧ z.length ≤ x.length + 2 + k := by
  have g := (submit _ _ _).mp h
  cases g with
  | call j a =>
    have u := lower a
    have d : cost (rest b) = (header b).length := by cases b <;> rfl
    rw [wrap,List.length_append] at e
    exact ⟨_,j,by omega⟩

theorem send (h : J x (some y)) :
    ∃ b u, J (wrap b x) (some (mark ++ u)) ∧
      (mark ++ u).length = (header b).length + y.length := by
  obtain ⟨k,t,rfl⟩ := hasZero h
  rcases natCases k with ⟨r,rfl⟩ | ⟨r,rfl⟩
  · refine ⟨false,gap (2*r) t,(submit _ _ _).mpr
      (.call h (.call (J.zero r t) (finalPart _))),?_⟩
    rw [List.length_append,gap,length_put,length_put,List.length_cons,List.length_cons]
    rw [show mark.length = 18 by rfl,show (header false).length = 18 by rfl]
  · refine ⟨true,gap (2*(r+1)) t,(submit _ _ _).mpr
      (.call h (.push (.call (J.zero (r+1) t) (finalPart _)))),?_⟩
    rw [List.length_append,gap,length_put,length_put,List.length_cons,List.length_cons]
    rw [show mark.length = 18 by rfl,show (header true).length = 19 by rfl]
    omega

theorem success (x : Word) :
    Success x ↔ Success (wrap false x) ∨ Success (wrap true x) := by
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨b,u,j,_⟩ := send h
    cases b
    · exact .inl ⟨_,j⟩
    · exact .inr ⟨_,j⟩
  · have g (b : Bool) (t : Success (wrap b x)) : Success x := by
      obtain ⟨y,j⟩ := t
      cases (submit _ _ _).mp j with
      | call h => exact ⟨_,h⟩
    exact Or.rec (g false) (g true)

def tape (w : Word) : Tape 2 := ⟨[O,O,I,I,I],I,chunk 0 w⟩

theorem sends_to_halt (h : J w (some (mark ++ u))) :
    HaltsFrom T19Machine 0 (tape w) := by
  rw [Live.machine_eq]
  have g : H (chunk 0 w) (chunk 0 (mark ++ u)) := Power.sound h
  apply (Formula.device g [O,I,I,I]).halts_of
  apply (zeroA .t19 _ _).halts_of
  exact Live.even_halts (.zero _) 5

theorem halts_needs (h : HaltsFrom T19Machine 0 (tape w)) : Success w := by
  rw [Live.machine_eq] at h
  exact Live.pair (Live.necessary ((Live.halts_iff (oneA .t19 _ _)).mp h))

theorem t19 (x : Word) :
    Success x ↔ HaltsFrom T19Machine 0 (tape (wrap false x)) ∨
      HaltsFrom T19Machine 0 (tape (wrap true x)) := by
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨b,u,j,_⟩ := send h
    cases b
    · exact .inl (sends_to_halt j)
    · exact .inr (sends_to_halt j)
  · rw [success]
    exact Or.imp halts_needs halts_needs

theorem witness (h : Space.probe w k = some (mark ++ u)) :
    Sister.Accepts (w ++ put O k []) := by
  have g : Space.probe (w ++ put O k []) 0 = some (mark ++ u) := by
    rw [Space.probe,put,List.append_nil,List.length_append,length_put,List.length_nil]
    exact h
  exact .again g (.halt (Sister.local_call (Space.even_run 0 3 []) _))

theorem necessary (h : Sister.Accepts (wrap b x ++ put O k [])) :
    ∃ z, Space.probe x k = some z := by
  have j : ∃ z, Space.probe (wrap b x) k = some z := by
    have d : ∃ z, Space.probe (wrap b x ++ put O k []) 0 = some z := by
      cases h with
      | halt p | again p => exact ⟨_,p⟩
    rw [Space.probe,put,List.append_nil,List.length_append,length_put,List.length_nil] at d
    exact d
  obtain ⟨z,a,e⟩ := (Space.limit _ _).mp j
  exact (Space.limit _ _).mpr (within a e)

def Hit (w : Word) (k : Nat) := ∃ u, Space.probe w k = some (mark ++ u)

theorem good (h : Space.probe x k = some z) :
    Hit (wrap false x) k ∨ Hit (wrap true x) k := by
  obtain ⟨y,i,j,d,u,_⟩ := (Space.calibrated _ _ _).mp h
  obtain ⟨b,v,p,e⟩ := send j
  have a : (mark ++ v).length = (wrap b x).length + 2 + i := by
    rw [e,wrap,List.length_append]
    omega
  have t := Space.padded p a u
  rw [List.append_assoc] at t
  cases b
  · exact .inl ⟨_,t⟩
  · exact .inr ⟨_,t⟩

def RunM7 (w : Word) (k : Nat) :=
  HaltsFrom Sister.M 0 (Sister.input (w ++ put O k []))

theorem hit_halts (h : Hit w k) : RunM7 w k := by
  obtain ⟨_,g⟩ := h
  exact (Sister.physical _).mpr (witness g)

theorem m7 (x : Word) (k : Nat) :
    (∃ z, Space.probe x k = some z) ↔ RunM7 (wrap false x) k ∨ RunM7 (wrap true x) k := by
  constructor
  · rintro ⟨_,p⟩
    exact Or.imp hit_halts hit_halts (good p)
  · exact Or.rec (fun h => necessary ((Sister.physical _).mp h))
      (fun h => necessary ((Sister.physical _).mp h))

theorem both (x : Word) (k : Nat) :
    Success x ∧ Success (x ++ put O k [I]) ↔
      RunM7 (wrap false x) k ∨ RunM7 (wrap true x) k :=
  (Fence.both _ _).trans (m7 x k)

theorem rays (x : Word) :
    Success x ↔ ∃ k, RunM7 (wrap false x) k ∨ RunM7 (wrap true x) k := by
  rw [Success,Space.finite_prefix]
  exact exists_congr (m7 x)

def decides (f : Word → Bool) : Prop :=
  ∀ w, f w = true ↔ ∃ k, RunM7 (wrap false w) k ∨ RunM7 (wrap true w) k

theorem checks {f : Word → Bool} (h : decides f) : Live.Checks f :=
  fun w => (h w).trans (rays w).symm

theorem of_decided {d} (h : MachineDecidedBy T19Machine d) : decides (fromMachine d) :=
  fun w => (checks_of_decided h w).trans (rays w)

theorem decided_of_rays {f : Word → Bool} (h : decides f) :
    MachineDecidedBy T19Machine (Live.decider (checks h)) :=
  Live.decided _

end Decidability.M4N2.Gliders.Scan.T19.Power.Relay
