import SphericalCodes.Rigidity.Energy

/-!
# The normalized relation

The relation controls the signed sum of the center defects up to an error
proportional to r times their absolute sum. This preserves the coefficient
one half in the stability estimate.
-/
noncomputable section
namespace SC.Rigidity.Pair
open scoped InnerProductSpace
open Finset
variable {d : ℕ} (p : Pair d)

lemma q_sq : (∑ i, p.q i ^ 2) = m d + ∑ i, p.v i ^ 2 := by
  simp only [v, sub_sq, sum_add_distrib, sum_sub_distrib, one_pow,
    mul_one, ← mul_sum, p.hsum, sum_const_m]
  ring

lemma test_q : (w d + p.τ) * (∑ i, p.v i ^ 2) ≤
    2 * (∑ i, p.Δ i * p.q i ^ 2) + p.Ξ := by
  have h : 0 ≤ ∑ i, ∑ j, (p.q i * p.q j * p.σ +
      if i = j then (2 * p.Δ i - w d - p.τ) * p.q i ^ 2 else 0) := by
    have hnn : 0 ≤ ⟪∑ i, p.q i • p.X i, ∑ j, p.q j • p.Y j⟫_ℝ := by
      rw [p.hrel]
      exact real_inner_self_nonneg
    rw [quad] at hnn
    refine hnn.trans (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_)
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl, Δ, p.e_eq, w, σ]
      exact le_of_eq (by ring)
    · rw [if_neg hij, add_zero]
      exact mul_le_mul_of_nonneg_left (p.hXY i j hij) (mul_nonneg (p.hq i) (p.hq j))
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true, ← sum_mul, ← mul_sum,
    p.hsum] at h
  have h' : (∑ i, (2 * p.Δ i - w d - p.τ) * p.q i ^ 2) =
      2 * (∑ i, p.Δ i * p.q i ^ 2) - (w d + p.τ) * (∑ i, p.q i ^ 2) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h', p.q_sq] at h
  unfold Ξ
  unfold σ at h
  linarith only [h, congrArg (fun a => m d * a) (ms d)]

lemma relation : 0.95 * (∑ i, p.v i ^ 2) ≤
    2 * (∑ i, p.Δ i) + p.Ξ + 26624 * p.r * p.B := by
  have hu : (∑ i, 2 * (p.Δ i * p.q i ^ 2)) ≤
      ∑ i, (2 * p.Δ i + 0.04 * p.v i ^ 2 + 104 * p.Δ i ^ 2) := by
    apply sum_le_sum
    intro i _
    have hδ : p.Δ i ≤ 0.000256 := by
      linarith [le_abs_self (p.Δ i), p.abs_Δ i, p.hr]
    rw [show p.q i = p.v i + 1 by unfold v; ring]
    linarith only [mul_le_mul_of_nonneg_right hδ (sq_nonneg (p.v i)),
      sq_nonneg (52 * p.Δ i - p.v i), sq_nonneg (p.v i)]
  simp only [sum_add_distrib, ← mul_sum] at hu
  have hnn : 0 ≤ ∑ i, p.v i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [hu, p.Δ_sq, p.test_q, mul_le_mul_of_nonneg_right p.w_low hnn,
    mul_nonneg p.ht hnn]

lemma sum_Δ : -(p.Ξ / 2) - 13312 * p.r * p.B ≤ ∑ i, p.Δ i := by
  have hnn : 0 ≤ ∑ i, p.v i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [hnn, p.relation]

lemma v_sq : (∑ i, p.v i ^ 2) ≤ 2.15 * p.B₀ := by
  have hδ : ∑ i, p.Δ i ≤ p.B := sum_le_sum fun i _ => le_abs_self _
  unfold B₀
  linarith only [hδ, p.relation, p.B_nn, p.Ξ_nn, mul_le_mul_of_nonneg_right p.hr p.B_nn]

lemma sum_W : (∑ i, p.v i • p.W i) = -(∑ i, p.W i) := by
  have h0 : (∑ i, p.q i • p.W i) = 0 := by
    simp only [W, smul_comm (p.q _) (1/2 : ℝ), ← smul_sum, smul_sub,
      sum_sub_distrib, p.hrel, sub_self]
  simp only [v, sub_smul, one_smul, sum_sub_distrib, h0, zero_sub]

lemma sum_W_sq : ⟪∑ i, p.W i, ∑ j, p.W j⟫_ℝ ≤ 4.4 * p.B₀ := by
  have h := p.W_bound p.v
  rw [p.sum_W, inner_neg_left, inner_neg_right, neg_neg] at h
  linarith only [h, p.v_sq, p.B₀_nn]

lemma sum_E : (∑ i, ∑ j, p.E i j) = ⟪∑ i, p.X i, ∑ j, p.Y j⟫_ℝ := by
  rw [sum_inner]
  simp only [E, Matrix.of_apply, sum_add_distrib, sum_sub_distrib,
    sum_ite_eq, mem_univ, if_true, inner_sum, sum_const_m, ms]
  ring

lemma sum_E_low : -(4.4 * p.B₀) ≤ ∑ i, ∑ j, p.E i j := by
  rw [p.sum_E]
  have h := p.sum_W_sq
  have hnn : 0 ≤ ⟪∑ i, p.U i, ∑ j, p.U j⟫_ℝ := real_inner_self_nonneg
  simp only [U, W, ← smul_sum, sum_add_distrib, sum_sub_distrib,
    real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_comm (∑ i, p.X i) (∑ j, p.Y j)] at h hnn
  linarith only [h, hnn]

def cap (i j : Idx d) : ℝ := if i = j then 2 * |p.Δ i| else p.τ

lemma E_le (i j : Idx d) : p.E i j ≤ p.cap i j := by
  by_cases h : i = j
  · subst j
    rw [E_diag, cap, if_pos rfl]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
  · rw [cap, if_neg h]
    exact p.E_off i j h

lemma cap_nn (i j : Idx d) : 0 ≤ p.cap i j := by
  unfold cap
  split
  · positivity
  · exact p.ht

lemma cap_row (i : Idx d) :
    (∑ j, p.cap i j) = 2 * |p.Δ i| + (m d - 1) * p.τ := by
  have h (j : Idx d) : p.cap i j =
      p.τ + (if i = j then 2 * |p.Δ i| - p.τ else 0) := by
    unfold cap; split <;> ring
  simp only [h, sum_add_distrib, sum_const_m, sum_ite_eq, mem_univ, if_true]
  ring

lemma cap_sum : (∑ i, ∑ j, p.cap i j) = 2 * p.B + p.Ξ := by
  simp only [cap_row, sum_add_distrib, sum_const_m, ← mul_sum, Ξ, B]
  ring

lemma sum_E_high : (∑ i, ∑ j, p.E i j) ≤ 2 * p.B₀ := by
  refine (sum_le_sum (fun i _ => sum_le_sum (fun j _ => p.E_le i j))).trans ?_
  rw [p.cap_sum, B₀]
  linarith [p.Ξ_nn]

lemma sum_XY_sq : ⟪∑ i, p.X i, ∑ j, p.X j⟫_ℝ + ⟪∑ i, p.Y i, ∑ j, p.Y j⟫_ℝ ≤
    22 * p.B₀ := by
  have h := p.sum_W_sq
  have h' := p.sum_E_high
  rw [p.sum_E] at h'
  simp only [W, ← smul_sum, sum_sub_distrib, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_sub_right, real_inner_comm (∑ i, p.X i) (∑ j, p.Y j)] at h
  linarith only [h, h', p.B₀_nn]

end SC.Rigidity.Pair
