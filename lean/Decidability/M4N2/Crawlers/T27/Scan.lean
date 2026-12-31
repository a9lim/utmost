import Decidability.M4N2.Crawlers.T27.Orbit

/-!
# Scanning the possible D returns

A pair of leading ones can always be moved to the pending U stack.
After a short initial calculation, the same invariant handles all
further pairs. The return with eight leading ones uses the T scan.
-/

namespace Decidability.M4N2.Crawlers.T27

open Utmost

def ones : Nat → Word → Word
  | 0, x => x
  | n+1, x => I :: ones n x

inductive Return (e : Word) : Word → Prop where
  | pair : Return e (I :: I :: e)
  | small : Return e (P (I :: e))
  | a {x} : Tail e x → Return e (A x)
  | special : Return e (eight (O :: I :: e))
  | b {x} : Tail e x → Return e (B x)
  | more {x} : Return e x → Return e (V x)

structure Regular (e r : Word) : Prop where
  above : Above r
  orbit : Orbit r
  dense : ∀ {x}, Tail e x → Settles (C (Z (Z x)) r)
  left : ∀ {x}, Tail e x → Settles (D (A x) r)

structure Accept (e r : Word) : Prop extends Regular e r where
  shortC : ∀ {x}, Tail e x → Settles (C (Z x) r)
  pair : e = [] → Settles (D [I,I] r)
  small : Settles (D (five (O :: I :: e)) r)
  large : ∀ {x}, Tail e x → Settles (D (five (O :: Z x)) r)

variable {e x r : Word}

theorem Regular.next (h : Regular e r) : Regular e (U r) :=
  ⟨h.above.u, h.orbit.next,
    fun k => Rank.reaches_of_reaches (cU _ _) (h.left k),
    fun _ => Rank.reaches_of_reaches (turnA _ _) (h.orbit.c _)⟩

theorem Regular.run {r : Word} (h : Regular e r)
    (base : ∀ s, Regular e s → Settles (F x s))
    (odd : ∀ s, Regular e s → Settles (F (I :: x) s))
    (n : Nat) : Settles (F (ones n x) r) := by
  match n with
  | 0 => exact base _ h
  | 1 => exact odd _ h
  | n+2 => exact Rank.reaches_of_reaches (stepU _ _) (h.next.run base odd n)

theorem ones_add (a b : Nat) (x) : ones (a+b) x = ones a (ones b x) := by
  induction a with
  | zero => rw [Nat.zero_add, ones]
  | succ a ih => rw [Nat.succ_add, ones, ih, ones]

theorem Regular.long (h : Regular e r) (m n : Nat) (le : m ≤ n) (x)
    (base : ∀ s, Regular e s → Settles (F (ones m x) s))
    (odd : ∀ s, Regular e s → Settles (F (I :: ones m x) s)) :
    Settles (F (ones n x) r) := by
  have eq := ones_add (n-m) m x
  rw [Nat.sub_add_cancel le] at eq
  rw [eq]
  exact h.run base odd _

theorem all2 (r) : Path (F [I,I] r) (D [I,I] r) := ⟨7, by cases r <;> rfl⟩

theorem all6 (r) : Path (F (V (V [])) r) (C (Z (Z (Z [I,I]))) r) :=
  (show Path (F (V (V [])) r) (F (five []) (V r)) from ⟨31, rfl⟩).trans
    ((all5 _).trans (cV _ _))

theorem Accept.unit (h : Accept e r) (b : Boundary e) (k : Nat) :
    Settles (F (ones (2+3*k) e) r) := by
  rcases b with rfl | b
  · cases k with
    | zero => exact Rank.reaches_of_reaches (all2 _) (h.pair rfl)
    | succ k =>
      apply h.toRegular.long 5 _ (by omega)
      · exact fun _ g => Rank.reaches_of_reaches (all5 _) (g.dense .two)
      exact fun _ g => Rank.reaches_of_reaches (all6 _) (g.dense (.zero _))
  exact h.toRegular.run (fun _ g => (b _ g.above).1) (fun _ g => (b _ g.above).2.1) _

theorem Accept.short (h : Accept e r) (k : Nat) :
    Settles (F (ones (1+3*k) (Z (I :: e))) r) := by
  match k with
  | 0 => exact Rank.reaches_of_reaches ⟨7, by cases r <;> rfl⟩ (h.shortC .two)
  | 1 => exact Rank.reaches_of_reaches (four _ _) h.small
  | _+2 =>
    apply h.toRegular.long 5 _ (by omega)
    · exact fun _ g => Rank.reaches_of_reaches (fiveZ _ _) (g.dense .three)
    exact fun _ _ => sixZI _ _

theorem Accept.a (h : Accept e r) (k : Nat) (t : Tail e x) :
    Settles (F (ones (1+3*k) (Z (Z x))) r) := by
  match k with
  | 0 =>
    exact Rank.reaches_of_reaches
      (show Path (F (A x) r) (C (Z (P x)) r) from ⟨7, by cases r <;> rfl⟩) (h.shortC (.single _))
  | 1 => exact Rank.reaches_of_reaches (four _ _) (h.large t)
  | _+2 =>
    apply h.toRegular.long 5 _ (by omega)
    · exact fun _ g => Rank.reaches_of_reaches (fiveZ _ _) (g.dense (.more t))
    exact fun _ g => Rank.reaches_of_reaches (sixZZ _ _) (g.dense (.zero _))

theorem Regular.special (h : Regular e r) (b : Boundary e) (k : Nat) :
    Settles (F (ones (8+3*k) (O :: I :: e)) r) := by
  apply h.long 8 _ (by omega)
  · intro s g
    rcases b with rfl | b
    · exact stuck _
    exact Rank.reaches_of_reaches ⟨17, rfl⟩ (b _ g.above.u.u.v.u).2.1
  intro s _
  exact Rank.reaches_of_reaches ⟨8, rfl⟩ (halt e (U (U (U (U s)))))

theorem Regular.b (h : Regular e r) (b : Boundary e) (k : Nat) (t : Tail e x) :
    Settles (F (ones (8+3*k) (O :: Z x)) r) := by
  apply h.long 8 _ (by omega)
  · exact fun _ g => Rank.reaches_of_reaches (enterB _ _) (g.orbit.toShort.scan g.above b t)
  intro s g
  exact Rank.reaches_of_reaches
    ((((stepU _ _).trans (stepU _ _)).trans (fiveZ _ _)).trans (twoU _ _)) (g.orbit.c _)

theorem Accept.scan (h : Accept e r) (b : Boundary e) (t : Return e x) : Settles (F x r) := by
  suffices ∀ k, Settles (F (ones (3*k) x) r) from this 0
  intro k
  induction t generalizing k with
  | pair => simpa only [Nat.add_comm 2, ones_add] using! h.unit b k
  | small => simpa only [Nat.add_comm 1, ones_add] using! h.short k
  | a t => simpa only [Nat.add_comm 1, ones_add] using! h.a k t
  | special => simpa only [Nat.add_comm 8, ones_add] using! h.toRegular.special b k
  | b t => simpa only [Nat.add_comm 8, ones_add] using! h.toRegular.b b k t
  | more _ ih =>
    have p := ih (k+1)
    rw [Nat.mul_succ, ones_add] at p
    exact p

end Decidability.M4N2.Crawlers.T27
