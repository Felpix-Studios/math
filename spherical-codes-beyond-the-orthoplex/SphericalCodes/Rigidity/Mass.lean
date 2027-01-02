import SphericalCodes.Rigidity.Relation

/-! # Total, quadratic and marginal bounds on the cross error -/
noncomputable section
namespace SC.Rigidity
open scoped InnerProductSpace
open Finset
variable {d : ℕ}

def mass (A : Matrix (Idx d) (Idx d) ℝ) := ∑ i, ∑ j, |A i j|
def row (A : Matrix (Idx d) (Idx d) ℝ) (i : Idx d) := ∑ j, |A i j|
def col (A : Matrix (Idx d) (Idx d) ℝ) (i : Idx d) := ∑ j, |A j i|
def sqMass (A : Matrix (Idx d) (Idx d) ℝ) := ∑ i, ∑ j, A i j ^ 2

lemma row_nn (A : Matrix (Idx d) (Idx d) ℝ) (i : Idx d) : 0 ≤ row A i :=
  sum_nonneg fun _ _ => abs_nonneg _

namespace Pair
variable (p : Pair d)

lemma E_abs_cap (i j : Idx d) : |p.E i j| ≤ 2 * p.cap i j - p.E i j := by
  rw [abs_le]
  constructor <;> linarith [p.E_le i j, p.cap_nn i j]

lemma E_mass : mass p.E ≤ 8.4 * p.B₀ := by
  have h := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => p.E_abs_cap i j
  simp only [sum_sub_distrib, ← mul_sum, p.cap_sum] at h
  unfold mass
  linarith only [h, p.sum_E_low, p.B_le, p.Ξ_nn, show p.B₀ = p.B + p.Ξ from rfl]

lemma E_abs (i j : Idx d) : |p.E i j| ≤ 1029 * p.r := by
  by_cases h : i = j
  · subst j
    rw [p.E_diag, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    linarith [p.abs_Δ i, p.r_pos]
  have hu := p.UU_abs i j
  rw [abs_le] at hu
  simp only [U, real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right] at hu
  rw [E, Matrix.of_apply, if_neg h, abs_le]
  have h1 := p.σ_le
  have h2 := p.hYX i j h
  unfold σ at h1 h2
  constructor <;> linarith [p.hXX i j h, p.hYY i j h, p.hXY i j h, p.ht, p.hsr, s_pos d]

lemma E_sq (hsmall : p.r * p.B₀ ≤ 0.0000205) : sqMass p.E ≤ 0.18 := by
  have h : sqMass p.E ≤ 1029 * p.r * mass p.E := by
    unfold sqMass mass
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (p.E_abs i j) (abs_nonneg _)
  linarith only [h, mul_le_mul_of_nonneg_left p.E_mass p.r_pos.le, hsmall]

lemma E_row (i : Idx d) :
    (∑ j, p.E i j) = ⟪p.X i, ∑ j, p.Y j⟫_ℝ := by
  simp only [E, Matrix.of_apply, sum_add_distrib, sum_sub_distrib,
    sum_ite_eq, mem_univ, if_true, inner_sum, sum_const_m, ms]
  ring

lemma E_col (i : Idx d) :
    (∑ j, p.E j i) = ⟪p.Y i, ∑ j, p.X j⟫_ℝ := by
  rw [real_inner_comm]
  simp only [E, Matrix.of_apply, sum_add_distrib, sum_sub_distrib,
    sum_ite_eq', mem_univ, if_true, sum_inner, sum_const_m, ms]
  ring

lemma cap_col (i : Idx d) : (∑ j, p.cap j i) = ∑ j, p.cap i j := by
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst j; rfl
  · simp [cap, hij, Ne.symm hij]

lemma cap_row_sq : (∑ i, (∑ j, p.cap i j)^2) ≤ 0.003 * p.B₀ := by
  have h : (∑ i, (∑ j, p.cap i j)^2) ≤ ∑ i, (8 * p.Δ i^2 +
      2 * ((m d - 1) * p.τ)^2) := by
    apply sum_le_sum
    intro i _
    rw [p.cap_row]
    nlinarith [sq_abs (p.Δ i), sq_nonneg (2 * |p.Δ i| - (m d - 1) * p.τ)]
  rw [sum_add_distrib, ← mul_sum, sum_const_m] at h
  have h1 : m d * (2 * ((m d - 1) * p.τ)^2) ≤ 0.002 * p.Ξ := by
    have hm : (m d - 1) * p.τ ≤ 0.001 := by linarith [p.hmt, p.ht]
    have := mul_le_mul_of_nonneg_right hm p.Ξ_nn
    unfold Ξ at *
    linarith
  unfold B₀
  linarith only [p.Δ_sq, h1, h, mul_le_mul_of_nonneg_right p.hr p.B_nn, p.B_nn, p.Ξ_nn]

private lemma row_sum_sq {u a b : ℝ} (hu : 0 ≤ u) (h : u ≤ 2 * a - b) :
    u^2 ≤ 16 * a^2 + 4/3 * b^2 := by
  nlinarith [sq_nonneg (6 * a + b), pow_le_pow_left₀ hu h 2]

lemma marginals : (∑ i, (row p.E i)^2) + (∑ i, (col p.E i)^2) ≤ 120 * p.B₀ := by
  have hr : (∑ i, (row p.E i)^2) ≤
      ∑ i, (16 * (∑ j, p.cap i j)^2 + 4/3 * ⟪p.X i, ∑ j, p.Y j⟫_ℝ^2) := by
    apply sum_le_sum
    intro i _
    apply row_sum_sq (row_nn _ _)
    rw [← p.E_row, mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun j _ => p.E_abs_cap i j
  have hc : (∑ i, (col p.E i)^2) ≤
      ∑ i, (16 * (∑ j, p.cap i j)^2 + 4/3 * ⟪p.Y i, ∑ j, p.X j⟫_ℝ^2) := by
    apply sum_le_sum
    intro i _
    apply row_sum_sq (sum_nonneg fun _ _ => abs_nonneg _)
    rw [← p.E_col, ← p.cap_col, mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun j _ => p.E_abs_cap j i
  simp only [sum_add_distrib, ← mul_sum] at hr hc
  linarith only [hr, hc, p.besselX (∑ i, p.Y i), p.besselY (∑ i, p.X i),
    p.sum_XY_sq, p.cap_row_sq, p.B₀_nn]

end Pair
end SC.Rigidity
