import Decidability.M4N2.Gliders.Scan.T19Shape

/-!
# Two odd gaps suffice for T19
-/

namespace Decidability.M4N2.Gliders.Scan.T19

open Utmost

inductive Tail : Word → Prop where
  | nil : Tail []
  | one (i) : Tail (odd i [])
  | two (i j w) : Tail (odd i (odd j w))

theorem Tail.cons {w} (t : Tail w) (i) : Tail (odd i w) := by
  cases t with
  | nil => exact .one i
  | one j => exact .two i j []
  | two j _ _ => exact .two i j _

def Shape (w : Word) : Prop := (∃ i, w = put I i []) ∨ Normal Tail w

variable {w x : Word}

theorem seed (k n : Nat) : Shape (put I k (pair .t19 (gap (2*n) []))) := by
  cases n with
  | zero => exact .inl ⟨k+3, by rw [put_add]; rfl⟩
  | succ n =>
    rw [Nat.mul_succ]
    exact .inr (Normal.prefix ⟨0, n, [], rfl, .nil⟩ k)

theorem has_zero (h : Run w (.a x)) : O ∈ w := by
  generalize e : Out.a x = u at h
  induction h generalizing x with
  | blank | zero | last | wall | long | done => contradiction
  | back k h _ =>
    cases k with
    | zero => cases e
    | succ k => simp [chunk, put]
  | again k h g ih ig =>
    have u := ih rfl
    clear e
    rename_i w x a
    suffices O ∈ put O k (I :: w) from .tail _ this
    cases k with
    | zero => exact .tail _ u
    | succ => exact .head _

theorem beyond (b : Beyond .t19 w) : Shape w := by
  induction b with
  | seed k n => exact seed k n
  | next k b t e ih =>
    rename_i w y a
    cases a with
    | done => contradiction
    | a x =>
      cases e
      rcases ih with ⟨n, rfl⟩ | h
      · have j := has_zero t
        clear b t
        induction n with
        | zero => contradiction
        | succ n ih => exact ih (List.mem_cons.mp j |>.resolve_left (by decide))
      obtain ⟨i, m, _, rfl, l, _, rfl, j, v, rfl, _⟩ :=
        (info t).2.2 (h.mono (by intros; trivial))
      exact .inr ((Normal.prefix ⟨i, m, _, rfl, Tail.two l j v⟩ 1).prefix k)
    | d x =>
      cases e
      rcases ih with ⟨i, rfl⟩ | h
      · obtain ⟨n, v, rfl, a⟩ := d_form t
        rcases a with ⟨_, rfl⟩ | a
        · exact seed k n
        exact (ones_nil_ne _ _ _ a.symm).elim
      apply Or.inr
      apply (crossed_d h t k).mono
      rintro u ⟨j, v, rfl, s⟩
      exact s.cons j

theorem core_eq (n m t) : core n m t = put I (2*n) (core 0 m t) :=
  put_add I (2*n) 3 _

theorem back_core (m : Nat) {r : Nat} {v : Word} (h : Run w (.d (gap (2*r) v))) :
    Run (chunk (2*m+2) w) (.a (core m r v)) := by
  have t := Eval.back (2*m+2) h
  rw [show core m r v = put I (2*m+1) (pair .t19 (O :: O :: gap (2*r) v)) by
    rw [core, box, put_add]; rfl]
  exact t

theorem empty (n m) : Run (core n m []) .done := by
  have h : Run (core m 0 []) .done := by
    rw [core_eq]
    exact pairs_done .wall _
  rw [core_eq]
  exact pairs_done (.again 0 (back_core m (r := 0) (v := []) .blank) h) _

theorem single (n m k) : Run (core n m (gap k [])) .done := by
  rw [core_eq]
  apply pairs_done
  induction k generalizing m with
  | zero => exact .done 0 (.done _ (.last 0))
  | succ k ih =>
    have h : Run (core m 0 (gap k [])) .done := by
      rw [core_eq]
      exact pairs_done (ih 0) _
    exact .again 0 (back_core m (r := 0) (v := gap k []) (.zero _)) h

def Need := ∀ n m i j t, Beyond .t19 (core n m (odd i (odd j t))) →
  ∃ a, Run (core n m (odd i (odd j t))) a

theorem remaining (g : Need) : Remaining .t19 := by
  rintro w h ⟨n, k, v, e⟩
  rcases beyond h with ⟨i, rfl⟩ | ⟨i, m, t, rfl, s⟩
  · exact (ones_nil_ne _ _ _ e.symm).elim
  have hp := (ones_eq (x := odd m t) (y := gap k v) (i := i+2) (j := 2*n+1) e).1
  obtain ⟨l, rfl⟩ : ∃ l, i = 2*l+1 := ⟨n-1, by omega⟩
  cases s with
  | nil => exact ⟨_, empty _ _⟩
  | one i => exact ⟨_, single _ _ _⟩
  | two i j t => exact g l m i j t h

end Decidability.M4N2.Gliders.Scan.T19
