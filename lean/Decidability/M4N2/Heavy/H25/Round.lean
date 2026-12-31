import Decidability.M4N2.Heavy.H25.Tape

/-!
# Three visits to the right end of #25

Write P(w) for the D output from B on 0w and R(w) for the D output
from E on w. A visit with payload 101w either settles within three
visits or returns with payload 101z, where z = P(R(P(w))). Every
sufficiently long chain passes through a payload of this form.
-/

namespace Decidability.M4N2.Heavy.H25

open Utmost Phase Out

abbrev P (w x : Word) := Scan b (O :: w) (d x)
abbrev R (w x : Word) := Scan e w (d x)

inductive Round : Word → Word → Prop where
  | mk : P w x → R x y → P y z → Round w z

def Termination := ∀ w, Acc (fun z w => Round w z) w

def Front (w : Word) := Settles (enter 2 (I :: w) [])

variable {w x y : Word} {u : Out}

theorem glider (l) : Settles (enter 3 l []) := by
  obtain ⟨hl, _, hd, _⟩ :=
    machineClosed.wellFormed_spec 2 (Mitm.wellFormed_of_check machineClosed_check)
  have c : ∀ i : Fin 2, machineClosed.nonhalt i.val 3 0 0 = true := by decide
  exact ⟨0, c ⟨_, machineClosed.classL_lt hl hd l⟩⟩

theorem Front.of_stop (a : Scan e w stop) : Front w :=
  Rank.reaches_of_reaches ⟨1, rfl⟩ (a.sound [I])

theorem Front.of_c (a : Scan e w (c x)) : Front w :=
  Rank.reaches_of_reaches ⟨1, rfl⟩ (Rank.reaches_of_reaches (a.sound [I])
    (Rank.reaches_of_reaches ⟨1, rfl⟩ (glider (O :: I :: x))))

theorem Front.prev (a : R w x) (h : Front x) : Front w :=
  Rank.reaches_of_reaches ⟨1, rfl⟩ (Rank.reaches_of_reaches (a.sound [I])
    (Rank.reaches_of_reaches ⟨1, rfl⟩ h))

theorem e01 (w) : R (O :: I :: w) (I :: I :: O :: w) := .ed .zi

theorem e101 (h : Scan e (I :: O :: w) u) :
    Scan e (I :: O :: I :: w) (flip u) :=
  .ec (.i .zi) h

theorem front11 (h : ∀ x, Scan b w (d x) → Front (I :: O :: I :: x)) :
    Front (I :: I :: w) := by
  obtain ⟨r, p⟩ := (scans w).1
  cases r with
  | stop => exact Front.of_stop (.halt (.i (.i p)))
  | c x => exact Front.of_c (.ec (.i (.i p)) (e01 x))
  | d x => exact Front.prev (.ed (.i (.i p))) (h x p)

theorem front101 (h : ∀ z, Round w z → Front (I :: O :: I :: z)) :
    Front (I :: O :: I :: w) := by
  obtain ⟨r, p⟩ := (scans (O :: w)).1
  cases r with
  | stop => exact Front.of_stop (e101 (.halt (.i p)))
  | c x => exact Front.of_c (e101 (.ed (.i p)))
  | d x =>
    obtain ⟨r, t⟩ := (scans x).2
    cases r with
    | stop => exact Front.of_stop (e101 (.ec (.i p) t))
    | c y => exact Front.of_c (e101 (.ec (.i p) t))
    | d y =>
      exact Front.prev (e101 (.ec (.i p) t))
        (Front.prev (e01 y) (front11 fun _ v => h _ (.mk p t v)))

theorem visits (term : Termination) (w) : Front (I :: O :: I :: w) := by
  induction term w with
  | intro _ _ ih => exact front101 ih

def Form : Out → Prop
  | d x => (∃ z, x = I :: z) ∨ ∃ z, x = O :: I :: z
  | _ => True

theorem flip_form (r) : Form (flip r) := by
  cases r with
  | stop | d => trivial
  | c => exact Or.inr ⟨_, rfl⟩

theorem Scan.form (h : Scan b w u) : Form u := by
  cases h with
  | zi | zzc => exact Or.inl ⟨_, rfl⟩
  | i | zzd => exact flip_form _
  | _ => trivial

theorem frontier (term : Termination) (w) : Front w := by
  have two : ∀ x, Front (I :: I :: x) :=
    fun _ => front11 (fun y _ => visits term y)
  have a : ∀ x, Form (d x) → Front (I :: x) := by
    intro x h
    rcases h with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · exact two _
    · exact visits term _
  obtain ⟨r, p⟩ := (scans w).1
  cases r with
  | stop => exact Front.of_stop (.halt p)
  | d x => exact Front.prev (.ed p) (a _ p.form)
  | c x =>
    obtain ⟨r, t⟩ := (scans x).2
    cases r with
    | stop => exact Front.of_stop (.ec p t)
    | d => exact Front.of_c (.ec p t)
    | c y => exact Front.prev (.ec p t) (Front.prev (e01 y) (two _))

end Decidability.M4N2.Heavy.H25
