import GraphSphericity.Midpoint.Pairs

/-! # Comparing signed and absolute combinations of the unpaired columns -/

noncomputable section
namespace GS.Midpoint
open EndStatement Finset
open scoped RealInnerProductSpace

variable {d M k : ℕ} {c : Fin M → ℝ} {s μ γ : ℝ}

/-- The diagonal cancels. The remaining coefficients of the Gram entries
are nonnegative, so all these entries can be bounded from above by s. -/
private theorem absolute_sq {Y : Fin k → Space d} (hY : Code Y s)
    (hs : 0 < s) (h : Fin k → ℝ) :
    ‖∑ j, |h j| • Y j‖^2 - ‖∑ j, h j • Y j‖^2 ≤ s * (∑ j, |h j|)^2 := by
  have hnorm (a : Fin k → ℝ) :
      ‖∑ i, a i • Y i‖^2 = ∑ i, ∑ j, (a i * a j) * ⟪Y i,Y j⟫ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [real_inner_smul_left,inner_sum,real_inner_smul_right,mul_assoc,mul_left_comm]
  have ht (i j) :
      (|h i| * |h j|) * ⟪Y i,Y j⟫ - (h i * h j) * ⟪Y i,Y j⟫ ≤
      s * (|h i| * |h j| - h i * h j) := by
    rw [← sub_mul,mul_comm s]
    by_cases he : i = j
    · simp [he,← sq]
    exact mul_le_mul_of_nonneg_left (hY.2 _ _ he)
      (sub_nonneg.mpr (by rw [← abs_mul]; exact le_abs_self _))
  have hsum := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => ht i j
  simp only [sum_sub_distrib,← mul_sum,← sum_mul,← sq] at hsum
  rw [hnorm,hnorm]
  linarith only [hsum,mul_nonneg hs.le (sq_nonneg (∑ i, h i))]

namespace Witness
variable (w : Witness c s μ d k)

/-- Multiply the two bounds on Yᵀx and Yᵀz by the appropriate coefficients. -/
lemma diff_sq :
    ‖w.x-w.z‖^2 ≤ 2*s*(∑ j, |w.h j|) + ‖w.x+w.z‖*‖∑ j, |w.h j| • w.Y j‖ := by
  have ht (j) :
      w.h j * ⟪w.Y j,w.x-w.z⟫ + |w.h j| * ⟪w.Y j,w.x+w.z⟫ ≤ 2*s*|w.h j| := by
    rw [inner_sub_right,inner_add_right]
    by_cases hj : 0 ≤ w.h j
    · rw [abs_of_nonneg hj]
      have ha : ⟪w.Y j,w.x⟫ ≤ s := w.average_bound (w.left j)
      linarith only [mul_le_mul_of_nonneg_left ha hj]
    rw [abs_of_neg (lt_of_not_ge hj)]
    have hb : ⟪w.Y j,w.z⟫ ≤ s := w.average_bound (w.right j)
    linarith only [mul_le_mul_of_nonpos_left hb (lt_of_not_ge hj).le]
  have hsum : ⟪∑ j, w.h j • w.Y j,w.x-w.z⟫ + ⟪∑ j, |w.h j| • w.Y j,w.x+w.z⟫ ≤
      2*s*(∑ j, |w.h j|) := by
    simp only [sum_inner,real_inner_smul_left,← sum_add_distrib,mul_sum]
    exact sum_le_sum fun i _ => ht i
  have he : w.x-w.z = ∑ j, w.h j • w.Y j := w.relation
  rw [← he,real_inner_self_eq_norm_sq] at hsum
  linarith only [hsum,(abs_le.mp (abs_real_inner_le_norm
    (∑ j, |w.h j| • w.Y j) (w.x+w.z))).1]

lemma diff_bound (hs : 0 < s) (hg : 0 ≤ γ) (hγ : 2*γ*μ = s*k) :
    ‖w.x-w.z‖ ≤ 2*√(2*s*γ) + ‖w.x+w.z‖*√(1+2*γ) := by
  let U := ‖w.x-w.z‖
  let W := ‖w.x+w.z‖
  let H := ∑ j, |w.h j|
  let V := ‖∑ j, |w.h j| • w.Y j‖
  have hu : 0 ≤ U := norm_nonneg _
  have hw : 0 ≤ W := norm_nonneg _
  have he : w.x-w.z = ∑ j, w.h j • w.Y j := w.relation
  have hH : s * H^2 ≤ 2*γ*U^2 := by
    have hcs : H^2 ≤ k * ∑ j, w.h j^2 := by
      simpa [H] using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin k => (1:ℝ)) (fun j => |w.h j|)
    calc
      _ ≤ s * (k * ∑ j, w.h j^2) := mul_le_mul_of_nonneg_left hcs hs.le
      _ = 2*γ * (μ * ∑ j, w.h j^2) := by rw [← mul_assoc,← hγ]; ring
      _ ≤ _ := by
        unfold U
        rw [he]
        exact mul_le_mul_of_nonneg_left (w.lower w.h) (by positivity)
  have h₁ : s*H ≤ √(2*s*γ)*U := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hH hs.le]
  have h₂ : V ≤ √(1+2*γ)*U := by
    have ha : V^2 - U^2 ≤ s*H^2 := by
      unfold U
      rw [he]
      exact absolute_sq w.code hs w.h
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [ha,hH]
  change U ≤ 2*√(2*s*γ) + W*√(1+2*γ)
  rcases hu.eq_or_lt with h | h
  · rw [← h]
    positivity
  apply le_of_mul_le_mul_right _ h
  have hb : U^2 ≤ 2*s*H + W*V := w.diff_sq
  linarith only [hb,h₁,mul_le_mul_of_nonneg_left h₂ hw]

end Witness
end GS.Midpoint
