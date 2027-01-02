import Decidability.M4N2.Gliders.T19M7.Seeds.TriSeedDecode

/-!
# Sharp length of the single-bit extension reduction

Parsing a canonical input gives back the original trit word exactly.
An arbitrary failed M7 input parses to a word fitting the same bound,
except for an immediately visible permanent trap.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Seed

open Double Double.Seven Lap
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B

open W Suffix
variable {x y : W} {w u : Word}

theorem fuel (l : n≤j) (b : n≤k) : parseAux j n=parseAux k n := by
  induction n using Nat.strongRecOn generalizing j k with
  | _ n ih =>
    by_cases h : n=0
    · subst n; cases j <;> cases k <;> simp [parseAux]
    cases j with
    | zero => exfalso; omega
    | succ j =>
      cases k with
      | zero => exfalso; omega
      | succ k =>
        rw [parseAux,parseAux,if_neg h,if_neg h]
        by_cases f : n%2=1
        · rw [if_pos f,if_pos f,ih (n/2) (by omega) (by omega : n/2≤j) (by omega : n/2≤k)]
        rw [if_neg f,if_neg f]
        by_cases a : F (n/4)=0
        · rw [if_pos a,if_pos a,ih (n/4) (by omega) (by omega : n/4≤j) (by omega : n/4≤k)]
        have := Lap.range (n/4)
        rw [if_neg a,if_neg a,ih (F (n/4)) (by omega) (by omega : F (n/4)≤j)
          (by omega : F (n/4)≤k)]

theorem parse_odd (n) : parse (2*n+1)=twiceP (parse n) := by
  rw [parse,parseAux,if_neg (by omega : 2*n+1≠0),if_pos (by omega : (2*n+1)%2=1),
    show (2*n+1)/2=n by omega,fuel (by omega : n≤2*n) (Nat.le_refl n)]
  rfl

theorem parse_four (d : Closed n) : parse (4*n)=useP (parse n) := by
  have := d.eligible.pos
  rw [parse,fuel (Nat.le_refl (4*n)) (by omega : 4*n≤4*n+1),parseAux,
    if_neg (by omega : 4*n≠0),if_neg (by omega : 4*n%2≠1),show 4*n/4=n by omega,
    if_pos d.off,fuel (by omega : n≤4*n) (Nat.le_refl n)]
  rfl

def skip : Program → Nat → Program
 | .power k,j => .power (k+j)
 | .shift x k,j => .shift x (k+j)

theorem skip_more (v j) :
    skip (twiceP v) j=skip v (j+1) := by
  cases v <;> simp only [twiceP,skip] <;> congr 1 <;> omega

theorem parse_zeros (n j) : parse (pack (Block.zeros j e) n)=skip (parse n) (2*j) := by
  induction j generalizing n with
  | zero =>
    rw [Block.zeros,pack]
    cases parse n <;> rfl
  | succ j ih =>
    rw [Block.zeros,pack,ih,show 4*n+3=2*(2*n+1)+1 by omega,parse_odd,parse_odd,
      skip_more,skip_more,Nat.mul_succ]

theorem parse_tail (x k) :
    parse (pack (Band.putTail x k) 1)=skip (parse (code x)) k := by
  rw [Band.putTail,pack_cat]
  rcases natCases k with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [Band.tail0,pack,parse_zeros]; rfl
  rw [Band.tail1,pack,parse_zeros,show 8*pack x 1+1=2*code x+1 by unfold code; omega,
    parse_odd,skip_more]

theorem parse_code (x) : parse (code x)=.shift x 0 := by
  generalize he : width x=n
  induction n using Nat.strongRecOn generalizing x with
  | _ n ih =>
    rw [code,parse_four (Closed.one.pack x)]
    rcases Band.split x with ⟨j,rfl⟩|⟨u,k,rfl⟩
    · rw [parse_zeros,show parse 1=.power 1 by rfl,skip,useP,
        if_pos (by omega : (1+2*j)%2=1),show (1+2*j)/2=j by omega]
    · rw [Band.total] at he
      rw [parse_tail,ih _ (by omega : width u<n) u rfl,skip,useP,Nat.zero_add]

def Small (k : Nat) : Program → Prop
 | .power j => j≤k
 | .shift x j => width x+3+j≤k ∨ ∃ y, x=t y

theorem Small.twice {v} (h : Small k v) : Small (k+1) (twiceP v) := by
  cases v with
  | power => exact Nat.succ_le_succ h
  | shift =>
    rw [twiceP,Small]
    rcases h with l|t
    · exact .inl (Nat.succ_le_succ l)
    · exact .inr t

theorem Small.use {v} (h : Small k v) : Small (k+2) (useP v) := by
  cases v with
  | power j =>
    rw [Small] at h
    rw [useP,Small]
    split
    · left; rw [Budget.width_zero,width]; omega
    · exact .inr ⟨_,rfl⟩
  | shift x j =>
    rw [useP,Small]
    rcases h with l|⟨_,rfl⟩
    · left; rw [Band.total]; omega
    · exact .inr ⟨_,rfl⟩

theorem parse_pass (p : 0<F n) : parse (4*n)=twiceP (parse (F n)) := by
  have := Lap.range n
  rw [parse,fuel (Nat.le_refl (4*n)) (by omega : 4*n≤4*n+1),parseAux,
    if_neg (by omega : 4*n≠0),if_neg (by omega : 4*n%2≠1),show 4*n/4=n by omega,
    if_neg (by omega : F n≠0),fuel (by omega : F n≤4*n) (Nat.le_refl _)]
  rfl

theorem small (l : n<2^k) (a : F n=0) : Small k (parse n) := by
  induction n using Nat.strongRecOn generalizing k with
  | _ n ih =>
    by_cases h : n=0
    · subst n; exact Nat.zero_le _
    rcases E.full (Nat.pos_of_ne_zero h) with e|⟨j,rfl,d⟩
    · rcases e.split with ⟨j,rfl⟩|⟨j,rfl,d⟩
      · cases k with
        | zero => exfalso; omega
        | succ k =>
          rw [Nat.pow_succ] at l
          rw [Double.Seven.odd] at a
          rw [parse_odd]
          exact (ih _ (by omega : j<2*j+1) (by omega : j<2^k) (by omega)).twice
      · have := d.pos
        match k with
        | 0 | 1 => exfalso; omega
        | k+2 =>
          rw [Nat.pow_succ,Nat.pow_succ] at l
          by_cases p : F j=0
          · rw [parse_four ⟨d,p⟩]
            exact (ih _ (by omega : j<4*j) (by omega : j<2^k) p).use
          · have := Double.Seven.bound d.pos
            rw [Double.Seven.nested d] at a
            rw [parse_pass (by omega : 0<F j)]
            exact (ih _ (by omega : F j<4*j) (by rw [Nat.pow_succ]; omega : F j<2^(k+1))
              (by omega)).twice
    · rw [Double.Seven.base d] at a
      have := d.pos; exfalso; omega

def Resolved (n) := ∃ b, Stack.Settled (demand (parse n)) b

theorem through_iff (k) :
    Stack.Through k ↔ ∀ n, n<2^(k+3) → F n=0 → Resolved n := by
  constructor
  · intro p n l d
    have a := small l d
    unfold Resolved
    generalize hb : parse n=v at a ⊢
    cases v with
    | power => exact ⟨_,.yes .endWord⟩
    | shift x j =>
      rw [Small] at a
      rcases a with t|⟨_,rfl⟩
      · exact p x (by omega)
      · exact ⟨_,.trap _⟩
  · intro p x l
    have t := p _ (room (x:=x) (by omega : width x+3≤k+3)) (closed x).off
    rw [Resolved,parse_code,demand] at t
    exact t

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Seed
