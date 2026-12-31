import Decidability.M4N2.Gliders.M6.Train

/-!
# The two-parameter drift of M6

Two frontier returns transform the leading 4r+4 zeros and 2a
copies of 10 into 2(a+r)+4 zeros and a+r copies of 10. The
positive even run at the end stays fixed, and the arbitrary
suffix gains 10. In particular a = r gives the drift, and a+r
even gives a direct entrance into one.
-/

namespace Decidability.M4N2.Gliders.M6

open Decidability.M4N2.CDScan Variant Utmost

abbrev body (b n x) := train b (A (tail n x))
abbrev front (r a n x) := zeros (4*r+4) (A (body (2*a) n x))
abbrev back (b n x) := zeros (2*b+4) (A (body b n x))
abbrev other (b n x) := ones (2*b+5) (U (body b n x))
abbrev key (a n x) := front a a n x

theorem firstReturn (r a n x) :
    R clear (front r a n x) (other (a+r) n (T x)) := by
  have p := (runPairs a n x).swap (advanceN (a+1) a r _)
  rw [show a+1+r = a+r+1 by omega] at p
  have q : Power clear (2*r+2+1) (H (body (2*a) n x)) (other (a+r) n (T x)) :=
    p.last (.odd (a+r+1) _)
  unfold front
  rw [show 4*r+4 = 2*(2*r+2) by omega]
  exact q.resume

theorem secondReturn (b n x) : R clear (other b n x) (back b n x) :=
  .one ((first _).shift (2*b+4))

theorem pair_sound (r a n x) :
    Reaches (machine clear) (wall (front r a n x)) (wall (back (a+r) n (T x))) :=
  ((firstReturn r a n x).sound (by decide)).trans ((secondReturn _ _ _).sound (by decide))

theorem aligned (a n x) : back (a+a) n x = key a n x := by
  unfold back key front
  rw [show 2*(a+a)+4 = 4*a+4 by omega, show a+a = 2*a by omega]

theorem drift (a n x) : Reaches (machine clear) (wall (key a n x)) (wall (key a n (T x))) :=
  aligned a n (T x) ▸ pair_sound a a n x

theorem forever (a n x) : ¬ Halts (machine clear) (wall (key a n x)) := by
  refine perpetual (key a n) T (drift a n) ?_ x
  intro s e
  have p := ((r_iff (by decide : clear ≠ plain)).mp (firstReturn a a n s)).size
  have q := ((r_iff (by decide : clear ≠ plain)).mp (secondReturn (a+a) n (T s))).size
  rw [aligned, ← e, p] at q
  exact Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.le_succ _)) q

theorem basin (r a n x b) (h : a+r = b+b) :
    ¬ Halts (machine clear) (wall (front r a n x)) := by
  have e := pair_sound r a n x
  rw [h, aligned] at e
  obtain ⟨k,g⟩ := e
  intro p
  have s := halts_of_halts_run _ k _ p
  rw [g] at s
  exact forever _ _ _ s

end Decidability.M4N2.Gliders.M6
