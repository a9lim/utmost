import Decidability.M4N2.Gliders.T19M7.Seeds.TriSeedParse

/-!
# Deciding whether any single higher bit suffices

Compile a failed M7 argument to one T19 trit word or a power of two.
The compiler uses just the total B recursion and structural parsing.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Seed

open Double Double.Seven Lap
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B

open W Suffix
variable {x y : W} {w u : Word}

def parseAux : Nat → Nat → Program
 | 0,_ => .power 0
 | fuel+1,n =>
    if n=0 then .power 0 else
    if n%2=1 then twiceP (parseAux fuel (n/2)) else
    if F (n/4)=0 then useP (parseAux fuel (n/4))
    else twiceP (parseAux fuel (F (n/4)))

def parse (n) := parseAux n n

theorem dist_zero_iff (s) : Dist 0 s ↔ Meaning (.power 0) s := dist_zero

theorem parse_ok (g : F n=0) (l : n≤k) (s) :
    Dist n s ↔ Meaning (parseAux k n) s := by
  induction k generalizing n s with
  | zero =>
    rw [show n=0 by omega,parseAux]; exact dist_zero
  | succ k ih =>
    rw [parseAux]
    by_cases h : n=0
    · subst n; rw [if_pos rfl]; exact dist_zero
    rw [if_neg h]
    rcases E.full (Nat.pos_of_ne_zero h) with e|⟨j,rfl,d⟩
    · rcases e.split with ⟨j,rfl⟩|⟨j,rfl,d⟩
      · rw [if_pos (by omega : (2*j+1)%2=1),show (2*j+1)/2=j by omega,dist_odd,twiceP_iff]
        rw [Double.Seven.odd] at g
        exact exists_congr fun _ =>
          and_congr_left fun _ => ih (by omega : F j=0) (by omega) _
      · rw [if_neg (by omega : 4*j%2≠1),show 4*j/4=j by omega]
        have p := d.pos
        by_cases f : F j=0
        · rw [if_pos f,dist_four ⟨d,f⟩,useP_iff]
          constructor
          · rintro ⟨_,⟨_,_,a,t⟩,rfl⟩
            exact ⟨_,_,(ih f (by omega) _).mp ⟨_,a⟩,t,rfl⟩
          · rintro ⟨z,_,a,t,rfl⟩
            obtain ⟨_,b⟩ := (ih f (by omega) z).mpr a
            exact ⟨_,⟨_,_,b,t⟩,rfl⟩
        · rw [if_neg f,dist_pass d (by omega),twiceP_iff]
          rw [Double.Seven.nested d] at g
          have := Double.Seven.bound p
          exact exists_congr fun _ =>
            and_congr_left fun _ => ih (by omega : F (F j)=0) (by omega) _
    · rw [Double.Seven.base d] at g
      have := d.pos; exfalso; omega

theorem decode (g : F n=0) (s) : Dist n s ↔ Meaning (parse n) s :=
  parse_ok g (Nat.le_refl _) _

def demand : Program → W
 | .power _ => e
 | .shift x _ => x

theorem demand_iff (v) : Accept (demand v) ↔ ∃ s, Meaning v s := by
  cases v with
  | power k => exact iff_of_true (.done .endWord) ⟨_,rfl⟩
  | shift x k =>
    rw [demand,← accepts,possible (closed x).off]
    constructor
    · rintro ⟨_,_,t⟩; exact ⟨_,_,⟨_,t⟩,rfl⟩
    · rintro ⟨_,_,⟨_,t⟩,_⟩; exact ⟨_,_,t⟩

theorem possible_iff (g : F n=0) : Possible n ↔ Accept (demand (parse n)) := by
  rw [possible g,demand_iff]
  constructor
  · rintro ⟨_,s,t⟩; exact ⟨_,(decode g s).mp ⟨_,t⟩⟩
  · rintro ⟨s,a⟩
    obtain ⟨_,t⟩ := (decode g s).mpr a
    exact ⟨_,_,t⟩

def compile (test : W → Bool) (n : Nat) := test (demand (parse n))

theorem compile_ok {test} (p : Tri.Oracle test) : Oracle (compile test) :=
  fun _ g => (p _).trans (possible_iff g).symm

theorem of_decided {d} (p : Utmost.MachineDecidedBy Live.T19Machine d) :
    Oracle (compile (fun w => reduceOrbit (Live.fromMachine d) (Rays.core (Tri.value w)))) :=
  compile_ok (Tri.of_decided p)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Seed
