import Decidability.M4N2.Gliders.T19M7.Programs.TriLanguage

/-!
# Regularity of an output language is exactly the missing M7 hypothesis
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Timer

open Double Double.Seven Lap
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B

variable {w v u : Word}
local notation "M" => Double.Seven.start

variable {x y t b₀ l : Word} {i d₀ : Nat}

variable {L J K : Word → Prop}

def Entry (w : Word) (k : Nat) (x : Word) :=
  check k w=false ∧ reply k w=some (I::I::I::x)

theorem Entry.unique (g : Entry w k x) (h : Entry w k y) : x=y := by
  cases g.2.symm.trans h.2; rfl

theorem Entry.march (p : Entry w k x) : March (2*k+3) w x := by
  obtain ⟨_,m,e,_⟩ := progress p.1 p.2
  cases e
  exact m

theorem never_lit (p : LiveAt (M w)) (k : Nat) : check k w=false := by
  cases t : check k w with
  | false => rfl
  | true =>
    have f := (signal_iff _ _).mpr ((check_ok _ _).mp t)
    rw [signal,test_eq,test_eq] at f
    exact False.elim ((clear_iff _ _).mpr (fun i _ => (p (i+1)).2) f)

theorem Entry.live (p : LiveAt (M w)) (h : March (2*k+3) w x) : Entry w k x := by
  obtain ⟨v,a,b⟩ := open_word p k
  cases (cut (n:=0) h a).zero
  exact ⟨never_lit p k,b⟩

theorem Entry.exists (p : LiveAt (M w)) (k : Nat) : ∃ x, Entry w k x := by
  obtain ⟨v,a,_⟩ := open_word p k
  exact ⟨_,Entry.live p a⟩

theorem entry_reg (w k) : Reg (Entry w k) := by
  cases p : check k w with
  | true =>
    refine Reg.empty.of_iff (fun _ => ⟨?_,False.elim⟩)
    intro g; cases p.symm.trans g.1
  | false =>
    cases t : reply k w with
    | none =>
      refine Reg.empty.of_iff (fun _ => ⟨?_,False.elim⟩)
      intro g; cases t.symm.trans g.2
    | some v =>
      obtain ⟨u,_,rfl,_⟩ := progress p t
      have g : Entry w k u := ⟨p,t⟩
      exact (Reg.atom u).of_iff (fun _ => ⟨fun h => h.unique g,fun e => e.symm ▸ g⟩)

theorem ray_entry (p : LiveAt (M w)) (a : March (2*k+3) w (u++v))
    (g : Writes u t) (l : t.length=2*d) (j : Nat) :
    Entry w (k+d*j) (u++(times t j++v)) := by
  apply Entry.live p
  induction j with
  | zero => rw [Nat.mul_zero,Nat.add_zero,times,List.nil_append]; exact a
  | succ j ih =>
    have h := link ih ((show March t.length u (u++t) from g).append (times t j++v))
    rw [List.append_assoc,l,show 2*(k+d*j)+3+2*d=2*(k+d*(j+1))+3 by
      rw [Nat.mul_succ d]; omega] at h
    rw [times,List.append_assoc]; exact h

theorem full_ray (p : LiveAt (M w)) (a : March (2*k+3) w (u++v))
    (g : Writes u t) (l : t.length=2*d) :
    Reg (fun x => ∃ j, Entry w (k+d*j) x) := by
  refine (ray u t v).of_iff ?_
  intro x
  constructor
  · rintro ⟨i,f⟩; exact ⟨i,f.unique (ray_entry p a g l _)⟩
  · rintro ⟨i,rfl⟩; exact ⟨i,ray_entry p a g l _⟩

theorem reg_safe (p : Safe m (M w)) : Reg (Light w) := by
  obtain ⟨b,d,r,t⟩ := repeated p
  apply broken (Entry w) b d r (fun i _ => entry_reg w i)
  intro i _
  obtain ⟨_,_,_,_,l,a,g⟩ := t (b+i) (by omega)
  exact full_ray p.live a g l

theorem reg_short (f : ∀ i x, Entry w i x → i<b) : Reg (Light w) := by
  refine (Reg.finite (P:=Entry w) b (fun i _ => entry_reg w i)).of_iff ?_
  intro x
  constructor
  · rintro ⟨i,h⟩; exact ⟨i,f i x h,h⟩
  · rintro ⟨i,_,h⟩; exact ⟨i,h⟩

theorem reg_end (f : Double.Seven.Hits (M w)) : Reg (Light w) := by
  obtain ⟨i,g⟩ := f
  apply reg_short (b:=i)
  intro k x p
  by_cases t : k<i
  · exact t
  have := p.march.safe i (by omega)
  omega

theorem reg_absent (f : nth j (M w)=0) : Reg (Light w) := by
  apply reg_short (b:=j)
  intro k x p
  by_cases t : k<j
  · exact t
  obtain ⟨u,h,s⟩ := March_tail p.march
  have a : 0<nth (2*k+2+1) (M w) := by
    rw [nth_sum,h.num]
    exact (returned s).2
  have := positive_before a (by omega : j≤2*k+2+1)
  omega

def Classified (w : Word) :=
  Double.Seven.Hits (M w) ∨ (∃ i, Budget.Sweeps w i) ∨ (∃ m, Safe m (M w))

theorem regular_iff (w : Word) : Reg (Light w) ↔ Classified w := by
  constructor
  · intro h
    obtain ⟨k,g⟩ := h.pair
    cases t : check k w with
    | true =>
      have f := (signal_iff _ _).mpr ((check_ok _ _).mp t)
      obtain ⟨_,_,p⟩ := (time_iff _ _).mp f
      exact .inl ⟨_,p⟩
    | false =>
      right
      cases d : Space.probe (query k w) 0 with
      | none =>
        obtain ⟨i,_,p⟩ := sweep_out t d
        exact .inl ⟨i,p⟩
      | some v =>
        obtain ⟨x,p,rfl,_⟩ := progress t d
        exact .inr ((insert_iff _).mpr (g x ⟨k,t,d⟩ (by rw [p.len]; omega)))
  · rintro (p|⟨_,p⟩|⟨_,p⟩)
    · exact reg_end p
    · exact reg_absent (always_sweep p)
    exact reg_safe p

theorem wild_language (w : Word) : Wild (M w) ↔ ¬Reg (Light w) := by
  constructor
  · rintro ⟨h,g⟩ p
    rcases (regular_iff _).mp p with t|⟨i,t⟩|⟨m,t⟩
    · exact no_hit h t
    · have := (h (i+1)).1; rw [always_sweep t] at this; omega
    exact g ⟨_,t.bounded⟩
  · intro p
    have a : LiveAt (M w) := by
      intro i
      have g : nth i (M w)≠0 := fun t => p (reg_absent t)
      have b : nth i (M w)%2≠1 := fun t => p (reg_end ⟨i,t⟩)
      constructor <;> omega
    exact ⟨a,fun f => p ((regular_iff _).mpr (.inr (.inr ((bounded_iff _).mpr ⟨a,f⟩))))⟩

theorem immune (p : Wild (M w)) (h : Reg L) (sub : ∀ x, L x → Light w x) :
    ∃ b, ∀ x, L x → x.length≤b := by
  obtain ⟨b,t⟩ := h.pair
  refine ⟨b,fun x g => ?_⟩
  apply Nat.le_of_not_gt
  intro l
  obtain ⟨_,u⟩ := (insert_iff _).mpr ((t x g l).map sub)
  exact p.2 ⟨_,u.bounded⟩

theorem all_regular : (∀ w, Reg (Light w)) ↔ NoWild := by
  constructor
  · intro f n h
    obtain ⟨w,rfl⟩ := representative (n:=n) (h 0).1 (h 0).2
    rcases (regular_iff (w++[O])).mp (f _) with t|⟨j,t⟩|⟨m,t⟩
    · exact (no_hit h t).elim
    · have a := (h (j+1)).1; rw [always_sweep t] at a; exact False.elim (Nat.lt_irrefl _ a)
    exact ⟨_,t.bounded⟩
  · intro f w
    apply Classical.byContradiction
    intro g
    obtain ⟨p,h⟩ := (wild_language _).mpr g
    exact h (f _ p)

theorem outcome (d : TooWide n (2^(k+1)-1) (2^(k+1)) → False) :
    Finishes n := by
  cases h : Lap.test n k with
  | none => exact (d (test_more h)).elim
  | some b => exact ⟨_,_,h⟩

theorem done_hit (p : Double.Seven.Hits n) : Finishes n := by
  obtain ⟨i,h⟩ := p
  apply outcome (k:=i)
  intro d
  have := (d.before (Double.Seven.power_bound i)).2
  omega

theorem done_off (p : nth i n=0) : Finishes n := by
  apply outcome (k:=i)
  intro d
  have := (d.before (Double.Seven.power_bound i)).1
  omega

theorem done_small (p : Bounded n d) : Finishes n := by
  apply outcome (k:=d)
  intro a
  obtain ⟨i,_,t⟩ := a.large
  have := p i
  have := Double.Seven.power_bound d
  omega

theorem stops_of_regular (f : ∀ w, Reg (Light w)) : Stops := by
  intro n
  by_cases z : n=0
  · exact done_off (i:=0) z
  by_cases a : n%2=1
  · exact done_hit ⟨0,a⟩
  obtain ⟨w,rfl⟩ := representative (n:=n) (by omega) (by omega)
  rcases (regular_iff (w++[O])).mp (f _) with p|⟨_,p⟩|⟨_,p⟩
  · exact done_hit p
  · exact done_off (always_sweep p)
  · exact done_small p.bounded

def run (f : ∀ w, Reg (Light w)) := Lap.solve (stops_of_regular f)

theorem machine (f : ∀ w, Reg (Light w)) :
    Utmost.MachineDecidedBy Sister.M
      (Sister.decideWith (Double.Seven.checks (Lap.oracle (stops_of_regular f)))) :=
  Lap.decided (stops_of_regular f)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Timer
