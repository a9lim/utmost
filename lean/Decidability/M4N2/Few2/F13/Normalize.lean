import Decidability.M4N2.Few2.F13.Rules

/-!
# Normalizing a product of requests

Rewrite adjacent request/block pairs and drop exposed output blocks.
Only a product with a successful execution needs to normalize. The
budget of the execution decreases at every such step. The reverse
implication holds for every choice of rewrite.
-/

namespace Decidability.M4N2.Few2.F13.Requests

inductive Rewrite : Stack → Stack → Prop where
  | here : Rule a c t → Rewrite (a :: raw c :: r) (t ++ r)
  | next : Pending a → Rewrite s t → Rewrite (a :: s) (a :: t)

inductive Strip : Stack → Stack → Prop where
  | done : Ready s → Strip s s
  | emit : Strip s t → Strip (raw c :: s) t
  | step : Rewrite s u → Strip u t → Strip s t

theorem Strip.ready {s t} (h : Strip s t) : Ready t := by
  induction h with
  | done g => exact g
  | emit _ ih | step _ _ ih => exact ih

theorem Exec.join {s t x y w n m} (g : Exec s y x n) (f : Exec t w y m) :
    Exec (s ++ t) w x (n+m) := by
  induction g with
  | nil => rw [Nat.zero_add]; exact f
  | cons ha _ ih =>
    rw [Nat.add_assoc]
    exact .cons ha (ih f)

theorem Exec.split {s t w x n} (g : Exec (s ++ t) w x n) :
    ∃ y a b, Exec s y x a ∧ Exec t w y b := by
  induction s generalizing x n with
  | nil => exact ⟨_,_,_,.nil,g⟩
  | cons op s ih =>
    cases g with
    | cons ha f =>
      obtain ⟨_,_,_,p,q⟩ := ih f
      exact ⟨_,_,_,.cons ha p,q⟩

theorem rawRun (c w) : Act (raw c) w (c :: w) 1 := by
  cases c
  · exact .z
  · exact .p

theorem rawInv {c w x n} (g : Act (raw c) w x n) : x = c :: w ∧ n = 1 := by
  cases c <;> cases g <;> exact ⟨rfl,rfl⟩

theorem Rewrite.back {s t w x n} (h : Rewrite s t) (g : Exec t w x n) :
    ∃ m, Exec s w x m := by
  induction h generalizing x n with
  | @here a c t r f =>
    obtain ⟨_,_,_,p,q⟩ := g.split
    obtain ⟨_,j⟩ := retreat f p
    exact ⟨_,.cons j (.cons (rawRun c _) q)⟩
  | next _ _ ih =>
    cases g with
    | cons a r =>
      obtain ⟨_,j⟩ := ih r
      exact ⟨_,.cons a j⟩

theorem Strip.back {s t w} (h : Strip s t) (g : Runs t w) : Runs s w := by
  induction h with
  | done => exact g
  | @emit _ _ c _ ih =>
    obtain ⟨_,_,j⟩ := ih g
    exact ⟨_,_,.cons (rawRun c _) j⟩
  | step f _ ih =>
    obtain ⟨_,_,j⟩ := ih g
    exact ⟨_,f.back j⟩

theorem classify (a) : Pending a ∨ ∃ c, a = raw c := by
  cases a with
  | z => exact .inr ⟨.zero,rfl⟩
  | p => exact .inr ⟨.ten,rfl⟩
  | _ => exact .inl (by constructor)

theorem Exec.progress {s x w n} (g : Exec s w x n) :
    Ready s ∨ (∃ c r, s = raw c :: r) ∨ ∃ t m, m < n ∧ Rewrite s t ∧ Exec t w x m := by
  induction g with
  | nil => exact .inl .nil
  | @cons a y x i r w k ha f ih =>
    rcases classify a with ha' | ⟨c,rfl⟩
    · rcases ih with ok | ⟨c,r,rfl⟩ | ⟨t,m,lt,j,b⟩
      · exact .inl (.cons ha' ok)
      · cases f with
        | cons b g =>
          obtain ⟨rfl,rfl⟩ := rawInv b
          obtain ⟨t,m,hr,hg,lt⟩ := advance ha' ha
          exact .inr (.inr ⟨_,_,by omega,.here hr,hg.join g⟩)
      · exact .inr (.inr ⟨_,_,Nat.add_lt_add_left lt _,.next ha' j,.cons ha b⟩)
    exact .inr (.inl ⟨c,r,rfl⟩)

theorem normalize {s w} (h : Runs s w) : ∃ t, Strip s t ∧ Runs t w := by
  obtain ⟨x,n,g⟩ := h
  induction n using Nat.strongRecOn generalizing s x with
  | _ n ih =>
    rcases g.progress with ok | ⟨c,r,rfl⟩ | ⟨t,m,lt,r,f⟩
    · exact ⟨_,.done ok,_,_,g⟩
    · cases g with
      | cons a f =>
        obtain ⟨rfl,rfl⟩ := rawInv a
        obtain ⟨t,p,q⟩ := ih _ (by omega) _ f
        exact ⟨t,.emit p,q⟩
    obtain ⟨u,p,q⟩ := ih _ lt _ f
    exact ⟨u,.step r p,q⟩

end Decidability.M4N2.Few2.F13.Requests
