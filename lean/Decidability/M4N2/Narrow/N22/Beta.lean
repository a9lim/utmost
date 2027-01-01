import Decidability.M4N2.Narrow.N22.Response

/-!
# The exceptional tail Beta

H records the response of a probe on Beta. A zero index in the
inner D return peels off a smaller instance of the same problem.
-/

namespace Decidability.M4N2.Narrow.N22

open Out

inductive H : Word → Nat → Word → Prop where
  | carry : Probe x (d (S 0 y)) → H y k z → H x (k+1) z
  | stop : Probe x (d (S (i+1) y)) → R i y k z → H x 1 (S k z)
  | twice : Probe x (c (S i y)) → R i y j z → R (j+1) z k t → H x (k+1) t

variable {i j k : Nat} {x y z : Word} {a : Out}

theorem invBeta (h : Read (Beta x) a) :
    (∃ i y, Probe x (d (S i y)) ∧ a = d (U (S i y))) ∨
    ∃ i y j z, Probe x (c (S i y)) ∧ R i y j z ∧ a = d (S (j+1) z) := by
  rcases invU h with ⟨_,g,rfl⟩ | ⟨_,_,g,u,rfl⟩
  · cases probeShape g
    exact .inl ⟨_,_,g,rfl⟩
  · cases probeShape g
    obtain ⟨_,_,r,rfl⟩ := probeS u
    exact .inr ⟨_,_,_,_,g,r,rfl⟩

theorem probeUS (h : Probe (U (S i x)) a) :
    ∃ b, Probe (match i with | 0 => Beta x | n+1 => Gamma n x) b ∧ a = m b := by
  rcases invProbe h with ⟨_,g,rfl⟩ | ⟨_,_,g,t,rfl⟩ <;>
    obtain ⟨_,u,e⟩ := invReadU g <;> cases i <;> cases invGS u <;> cases e
  all_goals exact ⟨_,t,rfl⟩

theorem probeBeta (h : Probe (Beta x) a) : ∃ k y, H x k y ∧ a = d (S k y) := by
  generalize e : mass x = n
  induction n using Nat.strongRecOn generalizing x a with
  | _ n ih =>
    rcases invProbe h with ⟨_,g,rfl⟩ | ⟨_,_,g,t,rfl⟩
    · rcases invBeta g with ⟨_,_,_,b⟩ | ⟨_,_,_,_,_,_,b⟩ <;> cases b
    rcases invBeta g with ⟨i,y,p,b⟩ | ⟨_,_,_,_,p,r,b⟩ <;> cases b
    · obtain ⟨_,u,rfl⟩ := probeUS t
      cases i with
      | zero =>
        obtain ⟨_,_,f,rfl⟩ := ih (mass y) (e ▸ tail_lt p) u rfl
        exact ⟨_,_,.carry p f,rfl⟩
      | succ i =>
        obtain ⟨_,_,f,rfl⟩ := probeGamma u
        exact ⟨_,_,.stop p f,rfl⟩
    · obtain ⟨_,_,f,rfl⟩ := probeS t
      exact ⟨_,_,.twice p r f,rfl⟩

inductive Term : Word → Prop where
  | s {i : Nat} {x : Word} : Term (S i x)
  | alpha {x : Word} : Term (Alpha x)
  | beta {x : Word} : Term (Beta x)
  | gamma {i : Nat} {x : Word} : Term (Gamma i x)

theorem R.term (r : R i x k y) : Term y := by
  induction r with
  | @high i x =>
    match i with
    | 0 => exact .alpha
    | 1 => exact .beta
    | n+2 => exact .gamma (i := n)
  | low => exact .s
  | more _ _ _ ih => exact ih

theorem H.term (h : H x k y) : 0 < k ∧ Term y := by
  induction h with
  | carry _ _ ih => exact ⟨Nat.succ_pos _, ih.2⟩
  | stop => exact ⟨Nat.succ_pos _, .s⟩
  | twice _ _ r => exact ⟨Nat.succ_pos _,r.term⟩

end Decidability.M4N2.Narrow.N22
