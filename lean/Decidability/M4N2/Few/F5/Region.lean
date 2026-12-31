import Decidability.M4N2.Few.F5.Scan

/-!
# Lifting the two-letter recursion to arbitrary tapes

Interpret a run with a fixed suffix after its last letter. Either no
step touches that suffix, or we finish in a previously handled set of
words. This allows an induction adding one arbitrary bit at a time.
-/

namespace Decidability.M4N2.Few.F5

open Letter Result

def read (s : Word) : Letters → Word
  | [] => s
  | X :: w => one (read s w)
  | Y :: w => block (read s w)

theorem map_push (s r) :
    (push putY r).map (read s) = push block (r.map (read s)) := by
  cases r <;> rfl

theorem map_pairs (s n r) :
    (pairs putY n r).map (read s) = pairs block n (r.map (read s)) := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [pairs, map_push, map_push, ih, pairs]

theorem map_turn (s r u) :
    (turn putX putY r u).map (read s) = turn one block (r.map (read s)) (u.map (read s)) := by
  have h : u.inc.map (read s) = (u.map (read s)).inc := by cases u <;> rfl
  cases r with
  | b n w => exact map_pairs s n (.b 0 (X :: w))
  | c n _ => exact (map_pairs s n u.inc).trans (congrArg (pairs block n) h)
  | _ => rfl

def Covered (L : Word → Prop) (w : Word) : Prop :=
  ∃ r, Series w r ∧ r.All L

structure Region (L : Word → Prop) : Prop where
  x : ∀ w, L w → L (one w)
  y : ∀ w, L w → L (block w)
  scan : ∀ w, L w → Covered L (one w)

variable {L K : Word → Prop} {w s : Word} {u : Result Letters}

theorem Covered.mono (h : Covered L w) (le : ∀ v, L v → K v) : Covered K w := by
  obtain ⟨_, a, b⟩ := h
  exact ⟨_, a, b.mono le⟩

theorem Covered.pair (h : Covered L w) (reg : Region L) : Covered L (two w) := by
  obtain ⟨_, a, b⟩ := h
  exact ⟨_, a.pair, b.push reg.y⟩

theorem Covered.turn (h : Covered L w) (reg : Region L) : Covered L (zero w) := by
  obtain ⟨r, a, b⟩ := h
  cases r with
  | stop => exact ⟨_, a.turn .stop trivial, trivial⟩
  | d => exact ⟨_, a.turn .stop trivial, trivial⟩
  | b n x =>
    have e : All L (.b 0 (one x)) := reg.x _ b
    exact ⟨_, a.turn .stop trivial, e.pairs reg.y n⟩
  | c n x =>
    obtain ⟨v, e, f⟩ := reg.scan x b
    exact ⟨_, a.turn v e, f.inc.pairs reg.y n⟩

/-- A computation with `s` attached to every word either enters L or
reproduces the same result with `s` attached. -/
def Lift (L : Word → Prop) (s w : Word) (u : Result Letters) :=
  Covered L w ∨ Series w (u.map (read s))

theorem Lift.pair (h : Lift L s w u) (reg : Region L) :
    Lift L s (two w) (push putY u) := by
  rcases h with t | t
  · exact .inl (t.pair reg)
  · exact .inr (by rw [map_push]; exact t.pair)

theorem Lift.turn (h : Lift L s w u) (reg : Region L) (v)
    (arg : ∀ n z, u = .c n z → Lift L s (one (read s z)) v) :
    Lift L s (zero w) (turn putX putY u v) := by
  rcases h with a | a
  · exact .inl (a.turn reg)
  cases u with
  | c n z =>
    rcases arg n z rfl with ⟨t, hs, ht⟩ | b
    · exact .inl ⟨_, a.turn t hs, ht.inc.pairs reg.y n⟩
    · exact .inr (by rw [map_turn]; exact a.turn _ b)
  | _ => exact .inr (by rw [map_turn]; exact a.turn _ trivial)

theorem Run.lift {z} (h : Run z u) (reg : Region L)
    (last : Lift L s (one s) (.d 0 []))
    (endX : Lift L s (two s) .stop) :
    Lift L s (one (read s z)) u := by
  induction h with
  | nil => exact last
  | single => exact endX
  | @xy w => exact .inr (Series.base (one (read s w))).pair
  | xx _ ih => exact ih.pair reg
  | cut _ ih => exact (ih.turn reg .stop (by intros; contradiction)).pair reg
  | halt _ ih => exact (ih.turn reg .stop (by intros; contradiction)).pair reg
  | swap _ ih => exact (ih.turn reg .stop (by intros; contradiction)).pair reg
  | call _ _ ih ih' =>
    exact (ih.turn reg _ (by intro n x e; cases e; exact ih')).pair reg

def Extend (L : Word → Prop) (s w : Word) :=
  L w ∨ ∃ z, w = read s z

theorem Region.extend (reg : Region L) (all : Total)
    (last : Lift L s (one s) (.d 0 [])) (endX : Lift L s (two s) .stop) :
    Region (Extend L s) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro w (h | ⟨z, rfl⟩)
    · exact .inl (reg.x _ h)
    · exact .inr ⟨X :: z, rfl⟩
  · rintro w (h | ⟨z, rfl⟩)
    · exact .inl (reg.y _ h)
    · exact .inr ⟨Y :: z, rfl⟩
  · rintro w (h | ⟨z, rfl⟩)
    · exact (reg.scan _ h).mono fun _ hv => .inl hv
    · obtain ⟨r, a⟩ := all z
      rcases a.lift reg last endX with b | b
      · exact b.mono fun _ hv => .inl hv
      · refine ⟨_, b, ?_⟩
        cases r with
        | stop => trivial
        | b _ x | c _ x | d _ x => exact Or.inr ⟨x, rfl⟩

theorem covered (all : Total) (w : Word) :
    ∃ L, Region L ∧ L w ∧ Covered L w := by
  induction w with
  | nil =>
    have empty : Region fun _ => False := ⟨by simp, by simp, by simp⟩
    refine ⟨_, empty.extend (s := []) all (.inr Series.last) (.inr Series.blank.pair),
      .inr ⟨[], rfl⟩, _, Series.blank, trivial⟩
  | cons i w ih =>
    obtain ⟨L, reg, hw, h⟩ := ih
    have bit : ∀ i : Fin 2, i = O ∨ i = I := by decide
    rcases bit i with rfl | rfl
    · have h' := h.turn reg
      refine ⟨_, reg.extend (s := zero w) all (.inl ⟨_, Series.base w, hw⟩)
        (.inl (h'.pair reg)), .inr ⟨[], rfl⟩, h'.mono fun _ hv => .inl hv⟩
    · exact ⟨L, reg, reg.x _ hw, reg.scan _ hw⟩

theorem scans (all : Total) (w) : ∃ r, Series w r := by
  obtain ⟨_, _, _, _, s, _⟩ := covered all w
  exact ⟨_, s⟩

end Decidability.M4N2.Few.F5
