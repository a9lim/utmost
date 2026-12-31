import Decidability.M4N2.Few6.F19.Run

/-!
# An arbitrary suffix in place of the blank left end

A run on the pure prefix either lifts verbatim, leaving the suffix
in place, or consumes its first zero. After consumption, every
later argument still has a shorter suffix. The prefix may grow.
-/

namespace Decidability.M4N2.Few6.F19

open Decidability.M4N2.BDScan

def Short (n : Nat) (w : Word) : Prop :=
  ∃ x r, r.length ≤ n ∧ w = enc x r

def Finish (n : Nat) (w : Word) : Prop :=
  ∃ t, Pass w t ∧ ∀ z, t = some z → Short n z

def Closed (n) := ∀ w, Short n w → Finish n w

theorem Short.x {n v} (h : Short n v) : Short n (I :: v) := by
  obtain ⟨p,r,l,rfl⟩ := h
  exact ⟨X p,r,l,rfl⟩

theorem Short.y {n v} (h : Short n v) : Short n (U v) := by
  obtain ⟨p,r,l,rfl⟩ := h
  exact ⟨Y p,r,l,rfl⟩

theorem Short.ys {n v} (h : Short n v) (k) : Short n (alts k v) := by
  obtain ⟨p,r,l,rfl⟩ := h
  exact ⟨F19.ys k p,r,l,(enc_ys _ _ _).symm⟩

theorem short {n} (v : Word) (h : v.length ≤ n) : Short n v := ⟨[],v,h,rfl⟩

theorem Finish.stop {w} (n) (h : Pass w none) : Finish n w :=
  ⟨none,h,fun _ e => nomatch e⟩

theorem Finish.map {n v w} (h : Finish n v) (f : Word → Word)
    (keep : ∀ u, Short n u → Short n (f u))
    (lift : ∀ t, Pass v t → Pass w (t.map f)) : Finish n w := by
  obtain ⟨t,p,q⟩ := h
  refine ⟨_,lift _ p,fun z e => ?_⟩
  cases t with
  | none => cases e
  | some _ =>
    cases e
    exact keep _ (q _ rfl)

theorem Finish.more {n w} (h : Finish n w) : Finish (n+1) w := by
  obtain ⟨t,p,q⟩ := h
  refine ⟨_,p,fun z e => ?_⟩
  obtain ⟨a,r,l,g⟩ := q z e
  exact ⟨a,r,Nat.le_succ_of_le l,g⟩

theorem nested {n w} (h : Closed n) (m) (g : Finish n w) :
    Finish n (O :: ones (2*m+1) (U w)) := by
  obtain ⟨t,p,q⟩ := g
  cases t with
  | none => exact .stop _ (abort _ _ p)
  | some u =>
    exact (h _ ((q u rfl).ys (m+1))).map U (fun _ z => z.y) (fun _ => twice _ _ _ p)

theorem binary (k) : ∃ m, k = 2*m ∨ k = 2*m+1 := by
  exact ⟨k/2, by omega⟩

theorem ones_snoc (k v) : ones k (I :: v) = ones (k+1) v := by
  induction k with
  | zero => rfl
  | succ _ h => exact congrArg (I :: ·) h

theorem front {n} (h : Closed n) (k) (v : Word) (l : v.length ≤ n+1) :
    Finish n (O :: ones k v) := by
  match v with
  | [] => exact .stop _ (last _ _ (fun _ => ⟨2,rfl⟩))
  | i :: v =>
    rcases bit i with rfl | rfl
    · match v with
      | [] => exact .stop _ (last _ _ (fun _ => ⟨2,rfl⟩))
      | j :: v =>
        rcases bit j with rfl | rfl
        · exact .stop _ (last _ _ (fun _ => ⟨2,rfl⟩))
        change v.length + 2 ≤ n+1 at l
        have g := h _ (short v (by omega))
        obtain ⟨m,rfl|rfl⟩ := binary k
        · exact g.map _ (fun _ z => (z.ys (m+1)).x) (fun _ => single _ _)
        exact nested h m g
    rw [ones_snoc]
    exact front h (k+1) v (by rw [List.length_cons] at l; omega)
termination_by v.length

theorem extend {n} (h : Closed n) {r : Word} (l : r.length ≤ n)
    {w t} (p : Run w t) :
    Pass (enc w (O :: r)) (t.map (enc · (O :: r))) ∨ Finish n (enc w (O :: r)) := by
  induction p with
  | nil => exact .inr (front h 0 r (Nat.le_succ_of_le l))
  | oddEnd m =>
    rw [enc_xs]
    exact .inr ⟨_,odd m _ _ (bZero r),fun _ e => by
      cases e
      exact ((short r l).ys _).x.x⟩
  | evenEnd m =>
    rw [enc_xs]
    exact .inr ((h _ ((short r l).ys m)).map _ (fun _ g => g.y.x)
      (fun _ => even m _ _ (bZero r)))
  | lastY m =>
    change _ ∨ Finish n (U (enc (xs m []) (O :: r)))
    right
    rw [enc_xs]
    exact front h (m+1) (O :: r) (Nat.succ_le_succ l)
  | odd m v =>
    left
    rw [enc_xs]
    change Pass _ (some (J (enc (ys m (X v)) (O :: r))))
    rw [enc_ys]
    exact odd m _ _ (bZero _)
  | @even m v t _ ih =>
    rw [enc_xs]
    rw [enc_ys] at ih
    rcases ih with g | g
    · left
      cases t <;> exact even _ _ _ (bZero _) g
    exact .inr (g.map _ (fun _ z => z.y.x) (fun _ => even _ _ _ (bZero _)))
  | @single m v t _ ih =>
    change Pass (U (enc (xs (2*m+1) (Y v)) (O :: r))) _ ∨
      Finish n (U (enc (xs (2*m+1) (Y v)) (O :: r)))
    rw [enc_xs]
    rcases ih with g | g
    · left
      cases t with
      | none => exact single (m+1) _ g
      | some z =>
        change Pass _ (some (I :: enc (ys (m+2) z) (O :: r)))
        rw [enc_ys]
        exact single (m+1) _ g
    exact .inr (g.map _ (fun _ z => (z.ys (m+2)).x) (fun _ => single (m+1) _))
  | abort m v _ ih =>
    change Pass (U (enc (xs (2*m) (Y v)) (O :: r))) _ ∨
      Finish n (U (enc (xs (2*m) (Y v)) (O :: r)))
    rw [enc_xs]
    rcases ih with g | g
    · exact .inl (abort m _ g)
    exact .inr (nested h m g)
  | @twice m v u t _ _ ih jh =>
    change Pass (U (enc (xs (2*m) (Y v)) (O :: r))) _ ∨
      Finish n (U (enc (xs (2*m) (Y v)) (O :: r)))
    rw [enc_xs]
    rw [enc_ys] at jh
    rcases ih with g | g
    · rcases jh with f | f
      · left
        cases t <;> exact twice m _ _ g f
      exact .inr (f.map U (fun _ z => z.y) (fun _ => twice m _ _ g))
    exact .inr (nested h m g)

theorem enc_append (x y r) : enc (x ++ y) r = enc x (enc y r) := by
  induction x with
  | nil => rfl
  | cons i x ih =>
    rw [List.cons_append,enc,enc,ih]

theorem closed (total : Totality) (n) : Closed n := by
  induction n with
  | zero =>
    rintro _ ⟨x,r,l,rfl⟩
    cases r with
    | nil =>
      obtain ⟨t,g⟩ := total x
      refine ⟨_,pure g,fun _ e => ?_⟩
      cases t with
      | none => cases e
      | some v => cases e; exact ⟨v,[],l,rfl⟩
    | cons => exact False.elim (Nat.not_succ_le_zero _ l)
  | succ n ih =>
    rintro _ ⟨x,r,l,rfl⟩
    cases r with
    | nil => exact (ih _ ⟨x,[],Nat.zero_le _,rfl⟩).more
    | cons i r =>
      have h := Nat.le_of_succ_le_succ (show r.length + 1 ≤ n+1 from l)
      rcases bit i with rfl | rfl
      · obtain ⟨t,g⟩ := total x
        rcases extend ih h g with p | p
        · refine ⟨_,p,fun _ e => ?_⟩
          cases t with
          | none => cases e
          | some v => cases e; exact ⟨v,O :: r,l,rfl⟩
        exact p.more
      exact (ih _ ⟨x ++ [O],r,h,(enc_append x [O] r).symm⟩).more

theorem allPass (total : Totality) (w : Word) : ∃ t, Pass w t := by
  obtain ⟨t,p,_⟩ := closed total w.length _ (short w (Nat.le_refl _))
  exact ⟨t,p⟩

end Decidability.M4N2.Few6.F19
