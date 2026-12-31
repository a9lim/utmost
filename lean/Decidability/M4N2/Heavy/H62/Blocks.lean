import Decidability.M4N2.Heavy.H62.Scan

/-!
# The two repeated blocks of the blank orbit

The train is `(0111)^n 011`. An excursion on the train restores
it behind a new 1. In front of a train, runs of the block `01111`
can have unbounded length too. The law for crossing one more of
these blocks is `cross`. Only three endings have to be considered.
-/

namespace Decidability.M4N2.Heavy.H62

open Phase

def ones : Nat → Word → Word
  | 0, w => w
  | k+1, w => I :: ones k w

def gap (k : Nat) (w : Word) := O :: ones k w

def blocks : Nat → Word → Word
  | 0, w => w
  | k+1, w => gap 4 (blocks k w)

def rest : Nat → Word
  | 0 => [I, I]
  | n+1 => ones 3 (O :: rest n)

def train (n : Nat) := O :: rest n

theorem onTrain (n) : F (train n) c (train n) := by
  induction n with
  | zero => exact .oa .i
  | succ _ h => exact .oa (.ic h)

theorem front (n) : F (I :: train n) a (I :: rest n) := .io

theorem bare (n) : F (I :: rest n) d (I :: train n) := by
  cases n with
  | zero => exact .ia .i (.oa .i)
  | succ n => exact .ia (.ic (onTrain n)) (.oa (.ic (onTrain n)))

theorem end0 (n) : F (ones 3 (train n)) d (ones 4 (train n)) :=
  .ia (front n) (.od (bare n))

theorem end7 (n) : F (ones 3 (gap 7 (train n))) d (ones 10 (train (n+1))) := by
  have t := onTrain n
  have h := F.ia (.ic t) (.oa (.ic t))
  exact .ia .io (.od (.ia (.id h) (.od (.ia .io (.od h)))))

theorem end13 (n) :
    F (ones 3 (gap 13 (train n))) d (I :: blocks 3 (train (n+2))) := by
  have t := onTrain n
  have h := F.ia (.ic t) (.oa (.ic t))
  have g := F.ia (F.io (w := ones 3 (train n))) (.od h)
  have f := F.ia (.id h) (.od g)
  have u := F.ia (.ic (.oa (.ic t))) (.oa (.ic (.oa (.ic t))))
  exact .ia .io (.oa (.id (.ia (.id f) (.oa (.id (.ia (.id g) (.oa (.id u))))))))

theorem cross {z y} (h : F (ones 3 z) d y) :
    F (ones 3 (gap 4 z)) d (I :: gap 3 y) :=
  .ia .io (.oa (.id h))

theorem traverse {z y} (h : F (ones 3 z) d y) (k) :
    F (ones 3 (blocks (k+1) z)) d (I :: blocks k (gap 3 y)) := by
  induction k with
  | zero => exact cross h
  | succ k ih => exact cross ih

theorem pass0 (k n) :
    F (ones 3 (blocks (k+1) (train n))) d (I :: blocks k (gap 7 (train n))) :=
  traverse (end0 n) k

theorem pass7 (k n) :
    F (ones 3 (blocks (k+1) (gap 7 (train n)))) d (I :: blocks k (gap 13 (train (n+1)))) :=
  traverse (end7 n) k

theorem pass13 (k n) :
    F (ones 3 (blocks (k+1) (gap 13 (train n)))) d (I :: blocks (k+4) (train (n+2))) := by
  have h := traverse (end13 n) k
  have e : ∀ (i j) (w : Word), blocks i (blocks j w) = blocks (j+i) w := by
    intro i j w
    induction i with
    | zero => rfl
    | succ i ih => exact congrArg (gap 4) ih
  change F _ _ (I :: blocks k (blocks 4 (train (n+2)))) at h
  rw [e, Nat.add_comm 4 k] at h
  exact h

end Decidability.M4N2.Heavy.H62
