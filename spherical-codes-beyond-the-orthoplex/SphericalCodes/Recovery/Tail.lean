import SphericalCodes.Recovery.Table
import SphericalCodes.Kernel.Embed

/-!
# Testing outside the selected space

For a grid-averaged kernel only the omitted columns matter. Their
contribution to each row is bounded by C times the square root of
the omitted mass. The same bound holds for the operator norm on the
orthogonal complement of the selected cells.
-/

noncomputable section
open scoped RealInnerProductSpace Classical
open Finset SC.Kernel SC.Fixed
namespace SC.Recovery

variable {m : ℕ} {M τ : ℝ} {B : Op} {s : Finset (Fin m)}

def residual (m : ℕ) (B : Op) := P m * B * P m - B

def row (B : Op) (i : Fin m) := ‖star (residual m B) (cell i)‖

def RowBound (B : Op) (M : ℝ) (m : ℕ) : Prop :=
  ∀ i j : Fin m, |⟪cell i,B (cell j)⟫| ≤ M

def Tiny (s : Finset (Fin m)) (M τ : ℝ) : Prop :=
  (sᶜ.card:ℝ) * M^2 ≤ m * τ^2

lemma RowBound.tail (hb : RowBound B M m) (ht : Tiny s M τ) (i : Fin m) :
    (∑ j ∈ sᶜ, ⟪cell i,B (e m j)⟫^2) ≤ τ^2 := by
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sum]
  refine (sum_le_sum (g := fun _ => M^2) ?_).trans ?_
  · intro j _
    have hx := sq_le_sq.mpr ((hb i j).trans (le_abs_self _))
    have hj : cell j = Real.sqrt m • e m j := rfl
    rwa [hj,map_smul,real_inner_smul_right,mul_pow,Real.sq_sqrt hp.le] at hx
  · rw [sum_const,nsmul_eq_mul]
    exact ht

lemma RowBound.grid (hb : RowBound B M m) (ht : Tiny s M τ) (hτ : 0 ≤ τ)
    (i : Fin m) (z : H) (hz : z ∈ (space s)ᗮ) :
    |⟪cell i,(P m * B * P m) z⟫| ≤ ‖z‖ * τ := by
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have he : P m (cell i) = cell i := by rw [cell,map_smul,P_e]
  rw [mul_apply_eq_comp,mul_apply_eq_comp,← P_inner,he,P_apply_sum,map_sum,inner_sum]
  simp only [map_smul,real_inner_smul_right]
  rw [← sum_subset (subset_univ sᶜ) (f := fun j => ⟪e m j,z⟫ * ⟪cell i,B (e m j)⟫) ?_]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow]
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul ?_ (hb.tail ht i)
      (by positivity) (by positivity))
    refine (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans ?_
    rw [← P_norm_sq]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mpr (P_norm_le _ _)
  · intro j _ hj
    have ho := ((space s).mem_orthogonal _).mp hz _ (cell_mem s (by simpa using hj : j ∈ s))
    rw [cell,real_inner_smul_left] at ho
    rw [(mul_eq_zero.mp ho).resolve_left (by positivity),zero_mul]

lemma RowBound.op (hb : RowBound B M m) (hm : 0 < m) (ht : Tiny s M τ) (hτ : 0 ≤ τ)
    (z : H) (hz : z ∈ (space s)ᗮ) :
    ‖(P m * B * P m) z‖ ≤ ‖z‖ * τ := by
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ hp
  rw [mul_apply_eq_comp,mul_apply_eq_comp,P_norm_sq,mul_sum]
  have he (i : Fin m) : (m:ℝ) * ⟪e m i,B (P m z)⟫^2 ≤ (‖z‖ * τ)^2 := by
    have h := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hb.grid ht hτ i z hz)
    rwa [sq_abs,cell,real_inner_smul_left,mul_pow,Real.sq_sqrt hp.le,mul_apply_eq_comp,
      mul_apply_eq_comp,← P_inner,P_e] at h
  simpa using (sum_le_sum (s := univ) (fun i _ => he i))

lemma RowBound.test (hb : RowBound B M m) (ht : Tiny s M τ) (hτ : 0 ≤ τ)
    (i : Fin m) (hi : row B i ≤ τ) (z : H) (hz : z ∈ (space s)ᗮ) :
    |⟪cell i,B z⟫| ≤ ‖z‖ * (2*τ) := by
  have hr : |⟪cell i,residual m B z⟫| ≤ τ * ‖z‖ := by
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  rw [residual,sub_apply,inner_sub_right] at hr
  rw [abs_le]
  constructor <;> nlinarith [abs_le.mp hr, abs_le.mp (hb.grid ht hτ i z hz)]

end SC.Recovery
