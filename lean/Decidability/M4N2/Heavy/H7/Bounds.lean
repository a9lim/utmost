import Decidability.M4N2.Heavy.H7.Cost

/-!
# Cost decreases for recursive calls of #7

The first call removes two letters. The second call for V on a C
return uses the strict credit for that phase. Its B case only needs
a scan on a word of known form, dealt with separately.
-/

namespace Decidability.M4N2.Heavy.H7

open Letter Phase

variable {q : Phase} {w z : Word}

theorem Scan.bound (h : Scan q w z) : Bound q w z := by
  induction h with
  | x | y => unfold Bound; decide +kernel
  | @xy w =>
    obtain ⟨pos, le⟩ := xy_check (color w)
    refine ⟨pos, ?_⟩
    simp only [cost, color]
    omega
  | @xz w =>
    obtain ⟨pos, le⟩ := xz_check (color w)
    refine ⟨pos, ?_⟩
    simp only [cost, color]
    omega
  | @yy w =>
    obtain ⟨pos, le⟩ := yy_check (color w)
    refine ⟨pos, ?_⟩
    simp only [cost, color]
    omega
  | @yz w =>
    obtain ⟨pos, le⟩ := yz_check (color w)
    refine ⟨pos, ?_⟩
    simp only [cost, color]
    omega
  | @xxb w x _ ih =>
    obtain ⟨a, b⟩ := ih
    obtain ⟨pos, le⟩ := xxb_check (color w) (color x) a
    refine ⟨pos, ?_⟩
    simp only [cost, color]
    omega
  | @xxy w x _ ih =>
    obtain ⟨a, b⟩ := ih
    obtain ⟨pos, le⟩ := xxy_check (color w) (color x) a
    refine ⟨pos, ?_⟩
    simp only [cost, color]
    omega
  | @xxz w x _ ih =>
    obtain ⟨a, b⟩ := ih
    obtain ⟨pos, le⟩ := xxz_check (color w) (color x) a
    refine ⟨pos, ?_⟩
    simp only [cost, color]
    omega
  | @yxy w x _ ih =>
    obtain ⟨a, b⟩ := ih
    obtain ⟨pos, le⟩ := yxy_check (color w) (color x) a
    refine ⟨pos, ?_⟩
    simp only [cost, color]
    omega
  | @yxz w x _ ih =>
    obtain ⟨a, b⟩ := ih
    obtain ⟨pos, le⟩ := yxz_check (color w) (color x) a
    refine ⟨pos, ?_⟩
    simp only [cost, color]
    omega
  | @zx w x _ ih =>
    obtain ⟨a, b⟩ := ih
    obtain ⟨pos, le⟩ := zx_check (color w) (color x) a
    refine ⟨pos, ?_⟩
    simp only [cost, color]
    omega
  | @zy w x _ ih =>
    obtain ⟨a, b⟩ := ih
    obtain ⟨pos, le⟩ := zy_check (color w) (color x) a
    refine ⟨pos, ?_⟩
    simp only [cost, color]
    omega
  | @zz w x _ ih =>
    obtain ⟨a, b⟩ := ih
    obtain ⟨pos, le⟩ := zz_check (color w) (color x) a
    refine ⟨pos, ?_⟩
    simp only [cost, color]
    omega
  | @vb w x u _ _ ih ig =>
    obtain ⟨a, b⟩ := ih
    obtain ⟨c, d⟩ := ig
    obtain ⟨pos, le⟩ := vb_check (color w) (color x) a (color u) c
    refine ⟨pos, ?_⟩
    simp only [cost, color] at d ⊢
    omega
  | @vy w x u _ _ ih ig =>
    obtain ⟨a, b⟩ := ih
    obtain ⟨c, d⟩ := ig
    obtain ⟨pos, le⟩ := vy_check (color w) (color x) a (color u) c
    refine ⟨pos, ?_⟩
    simp only [cost, color]
    omega
  | @vz w x u _ _ ih ig =>
    obtain ⟨a, b⟩ := ih
    obtain ⟨c, d⟩ := ig
    obtain ⟨pos, le⟩ := vz_check (color w) (color x) a (color u) c
    refine ⟨pos, ?_⟩
    simp only [cost, color]
    omega

theorem xx_lt (w) : cost w < cost (X :: X :: w) := by
  have h := xx_cost (color w)
  simp only [cost, color]
  omega

theorem yx_lt (w) : cost w < cost (Y :: X :: w) := by
  have h := yx_cost (color w)
  simp only [cost, color]
  omega

theorem zx_lt (w) : cost w < cost (Z :: X :: w) := by
  have h := zx_cost (color w)
  simp only [cost, color]
  omega

theorem zy_lt (w) : cost w < cost (Z :: Y :: w) := by
  have h := zy_cost (color w)
  simp only [cost, color]
  omega

theorem zz_lt (w) : cost w < cost (Z :: Z :: w) := by
  have h := zz_cost (color w)
  simp only [cost, color]
  omega

theorem Scan.cy_lt (h : Scan cy w z) : cost z < cost w := by
  obtain ⟨a, b⟩ := h.bound
  have le := cy_credit _ _ a
  omega

theorem Scan.cz_lt (h : Scan cz w z) : cost z < cost w := by
  obtain ⟨a, b⟩ := h.bound
  have le := cz_credit _ _ a
  omega

end Decidability.M4N2.Heavy.H7
