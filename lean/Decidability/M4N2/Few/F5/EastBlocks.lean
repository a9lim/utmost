import Decidability.M4N2.Few.F5.East

/-!
# Two right blocks for #5

In this namespace X and Y represent 00 and 010 on the right,
independently of their interpretation on the left. F is the
successful return relation. Each leading triple XXX or XXY
leaves two pending 101 turns, with an extra 1 between them for XXY.
The base XY glides to the next Y.
-/

namespace Decidability.M4N2.Few.F5.East

open Utmost

open Exit Letter

def pack (r : Word) : Letters → Word
  | [] => r
  | X :: w => X0 (pack r w)
  | Y :: w => Y0 (pack r w)

abbrev m := Exit.flip putX

inductive G : Letters → Letters → Prop where
  | last : G (Y :: w) (X :: Y :: X :: X :: w)
  | more : G w x → G (X :: w) (X :: x)

mutual
  inductive F : Letters → Exit Letters → Prop where
    | glide : G w x → F (X :: Y :: w) (b x)
    | xxx : F w u → N u v → N v t → F (X :: X :: X :: w) t
    | xxy : F w u → N u v → N (m v) t → F (X :: X :: Y :: w) t

  inductive N : Exit Letters → Exit Letters → Prop where
    | pass : N (b x) (b (Y :: x))
    | again : F (X :: x) t → N (a x) (m t)
end

abbrev Next (x w : Letters) := F w (b x)

/-- A pending 101 in the physical scan. -/
inductive Pass : Exit Word → Exit Word → Prop where
  | pass : Pass (b x) (b (Y0 x))
  | again : Scan (X0 x) t → Pass (a x) (M t)

variable {r w x : Word} {u t : Exit Word}

theorem Scan.stride_inv (h : Scan (Z w) t) : ∃ u, Scan w u ∧ Pass u t := by
  cases h with
  | pass s => exact ⟨_, s, .pass⟩
  | again s f => exact ⟨_, s, .again f⟩

theorem Scan.merge_inv (h : Scan (O :: O :: I :: w) t) : ∃ u, Scan (X0 w) u ∧ t = M u := by
  cases h with
  | merge f => exact ⟨_, f, rfl⟩

theorem Exit.map_m (r : Word) (t : Exit Letters) :
    (m t).map (pack r) = M (t.map (pack r)) := by cases t <;> rfl

theorem Exit.val_map (r : Word) (t : Exit Letters) :
    (t.map (pack r)).val = pack r t.val := by cases t <;> rfl

/-- Order the untouched tail by length, breaking ties by its first bit. -/
def cost : Word → Nat
  | [] => 0
  | i :: r => 2 * r.length + 2 + i.val

def Small (k : Nat) (x : Word) : Prop :=
  ∃ (p : Letters) (r : Word), x = pack r p ∧ cost r < k

theorem small {k} (h : cost x < k) : Small k x := ⟨[], x, rfl, h⟩
theorem Small.pushX {k} (h : Small k x) : Small k (X0 x) := by
  obtain ⟨p, r, rfl, g⟩ := h
  exact ⟨X :: p, r, rfl, g⟩

theorem Small.pushY {k} (h : Small k x) : Small k (Y0 x) := by
  obtain ⟨p, r, rfl, g⟩ := h
  exact ⟨Y :: p, r, rfl, g⟩

theorem Small.flip {k} (h : Small k t.val) : Small k (M t).val := by
  cases t with
  | a x => exact h.pushX
  | b x => exact h

theorem Small.mono {i j} (h : Small i x) (le : i ≤ j) : Small j x := by
  obtain ⟨p, r, eq, g⟩ := h
  exact ⟨p, r, eq, Nat.lt_of_lt_of_le g le⟩

theorem cost_lo (w) : 2 * w.length ≤ cost w := by
  cases w <;> simp only [cost, List.length_nil, List.length_cons] <;> omega

theorem cost_hi (w) : cost w ≤ 2 * w.length + 1 := by
  cases w <;> simp only [cost, List.length_nil, List.length_cons] <;> omega

theorem cost_lt {u v : Word} (h : u.length < v.length) : cost u < cost v :=
  Nat.lt_of_le_of_lt (cost_hi _) (Nat.lt_of_lt_of_le (by omega) (cost_lo v))

def Lift (r : Word) (p : Letters) (t : Exit Word) : Prop :=
  Small (cost r) t.val ∨ ∃ e, F p e ∧ t = e.map (pack r)

def Good (w : Word) (t : Exit Word) : Prop :=
  ∀ r p, w = pack r p → Lift r p t

theorem Good.raw (g : Good w t) : Small (cost w) t.val := by
  rcases g w [] rfl with h | ⟨_, f, _⟩
  · exact h
  · cases f

theorem Good.small {k} (g : Good w t) (h : Small k w) : Small k t.val := by
  obtain ⟨p, u, rfl, lt⟩ := h
  rcases g u p rfl with s | ⟨e, _, rfl⟩
  · exact s.mono (Nat.le_of_lt lt)
  · exact ⟨e.val, u, Exit.val_map _ _, lt⟩

end Decidability.M4N2.Few.F5.East
