import SphericalCodes.Rigidity.Mass

/-! # The numerical constants of the exact mass lemma -/
noncomputable section
namespace SC.Rigidity.Pair
open Finset
open scoped RealInnerProductSpace
variable {d : ℕ} (p : Pair d)

private lemma row_bound {u a b : ℝ} (hu : 0 ≤ u) (h : u ≤ 2 * a - b) :
    u^2 ≤ 84 * a^2 + 1.05 * b^2 := by
  linarith only [sq_nonneg (40*a+b),pow_le_pow_left₀ hu h 2]

lemma marginal_product :
    Real.sqrt (∑ i, (row p.E i)^2) * Real.sqrt (∑ i, (col p.E i)^2) ≤ 49 * p.B₀ := by
  have hr : (∑ i, (row p.E i)^2) ≤
      ∑ i, (84 * (∑ j, p.cap i j)^2 + 1.05 * ⟪p.X i, ∑ j, p.Y j⟫^2) := by
    refine sum_le_sum fun i _ => row_bound (row_nn _ _) ?_
    rw [← p.E_row,mul_sum,← sum_sub_distrib]
    exact sum_le_sum fun j _ => p.E_abs_cap i j
  have hc : (∑ i, (col p.E i)^2) ≤
      ∑ i, (84 * (∑ j, p.cap i j)^2 + 1.05 * ⟪p.Y i, ∑ j, p.X j⟫^2) := by
    refine sum_le_sum fun i _ => row_bound (sum_nonneg fun _ _ => abs_nonneg _) ?_
    rw [← p.E_col,← p.cap_col,mul_sum,← sum_sub_distrib]
    exact sum_le_sum fun j _ => p.E_abs_cap j i
  simp only [sum_add_distrib,← mul_sum] at hr hc
  have h := sq_nonneg
    (Real.sqrt (∑ i, (row p.E i)^2) - Real.sqrt (∑ i, (col p.E i)^2))
  rw [sub_sq,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)] at h
  linarith only [h,hr,hc,p.besselX (∑ i, p.Y i),p.besselY (∑ i, p.X i),
    p.sum_XY_sq,p.cap_row_sq,p.B₀_nn]

/-- Lemma 3.5. The Frobenius bound also bounds the operator norm. -/
theorem exact_mass (ht : p.τ = 0) (hb : p.B ≤ 20) :
    -0.05 * p.B ≤ ∑ i, p.Δ i ∧ mass p.E ≤ 9 * p.B ∧ Real.sqrt (sqMass p.E) < 0.44 ∧
    Real.sqrt (∑ i, (row p.E i)^2) * Real.sqrt (∑ i, (col p.E i)^2) ≤ 49 * p.B := by
  have hx : p.Ξ = 0 := by rw [Ξ,ht,mul_zero]
  have he : p.B₀ = p.B := by rw [B₀,hx,add_zero]
  refine ⟨?_,?_,?_,by rw [← he]; exact p.marginal_product⟩
  · linarith only [p.sum_Δ,hx,mul_le_mul_of_nonneg_right p.hr p.B_nn,p.B_nn]
  · linarith only [he,p.E_mass,p.B_nn]
  · have hsmall : p.r * p.B₀ ≤ 0.0000205 := by
      rw [he]
      linarith only [hb,mul_le_mul_of_nonneg_right p.hr p.B_nn]
    exact (Real.sqrt_lt' (by norm_num : (0:ℝ) < 0.44)).mpr (by linarith only [p.E_sq hsmall])

end SC.Rigidity.Pair
