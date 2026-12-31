import Decidability.M4N2.Narrow.N54.Glider

/-!
# All left-frontier words of #54

Work under an arbitrary number of copies of M = 10000.
A C exit removes two bits from the remaining word. A B exit
takes two visits to leave a word starting with 00. After those
two zeros the suffix evolves by a simpler map, to either 10x
or 000x. Two applications on 000w give five zeros in front,
and two more give the marker, unless a scan settles earlier.
-/

namespace Decidability.M4N2.Narrow.N54

open Utmost Out

def Good (w : Word) : Prop := ∀ k, Settles (front (blocks k w))
def Safe (w : Word) : Prop := Good (Z w)

variable {w x : Word}

theorem done (p : Scan (Z w) stop) : Good w := by
  intro k
  have g : Scan (Z (blocks k w)) stop := by
    induction k with
    | zero => exact p
    | succ k h => exact .two (.cut (.two h))
  exact Rank.reaches_of_reaches ⟨3, rfl⟩ (g.sound [I])

theorem fromB (p : Scan w (b x)) (h : Safe x) : Good w := by
  intro k
  exact Rank.reaches_of_reaches (Reaches.trans (show Reaches machine
    (front (blocks k w)) (step machine (front (blocks k w))) from ⟨1, rfl⟩)
    (p.twice k)) (h (k+1))

theorem fromC (p : Scan w (c x)) (h : Good x) : Good w := by
  intro k
  have g := ((Visit.c p).prefix k).full
  rw [blocks_M] at g
  exact Rank.reaches_of_reaches g (h (k+1))

theorem Safe.done (p : Scan (Z w) stop) : Safe w := N54.done (.two p)

theorem Safe.fromB (p : Scan w (b x)) (h : Safe (R x)) : Safe w :=
  N54.fromB (.two p) h

theorem Safe.fromC (p : Scan w (c x)) (h : Safe (T x)) : Safe w :=
  N54.fromB (.two p) h

theorem Safe.marked (v) : Safe (Z (T (I :: v))) :=
  fun k => ⟨0, stripe_mark k v⟩

theorem Safe.threeStep (p : Scan (O :: w) (b x)) (h : Safe (Z (T x))) : Safe (T w) :=
  Safe.fromB (.two p) (Safe.fromC (.ib .base) h)

theorem Safe.five (w) : Safe (Z (T w)) := by
  rcases zero_cases w with p | ⟨x, p⟩
  · exact Safe.done (.two (.two (.two p)))
  · exact Safe.threeStep (.two p) (Safe.marked (O :: x))

theorem Safe.three (w) : Safe (T w) := by
  rcases zero_cases w with p | ⟨x, p⟩
  · exact Safe.done (.two (.two p))
  · exact Safe.threeStep p (Safe.five _)

theorem Safe.ten (w) : Safe (R w) := by
  rcases zero_cases w with p | ⟨x, p⟩
  · exact Safe.done (.two (.cut p))
  · exact Safe.fromC (.ib p) (Safe.three _)

theorem safe (w) : Safe w := by
  obtain ⟨u, p⟩ := scans w
  cases u with
  | stop | a => exact Safe.done (.two p)
  | b => exact Safe.fromB p (Safe.ten _)
  | c => exact Safe.fromC p (Safe.three _)

theorem good (w) : Good w := by
  generalize he : w.length = n
  induction n using Nat.strongRecOn generalizing w with
  | _ n prev =>
    obtain ⟨u, p⟩ := scans w
    cases u with
    | stop | a => exact done (.two p)
    | b => exact fromB p (safe _)
    | c x =>
      have e : x.length + 2 = w.length := p.size
      exact fromC p (prev _ (by show x.length < n; omega) x rfl)

theorem frontier (w) : Settles (front w) := good w 0

end Decidability.M4N2.Narrow.N54
