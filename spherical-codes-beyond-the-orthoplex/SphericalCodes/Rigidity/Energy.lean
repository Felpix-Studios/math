import SphericalCodes.Rigidity.Basic

/-!
# Gram estimates for a paired family

A one-sided bound on the pairwise products gives the requisite Bessel
bound directly, by testing the Gram form a second time on |q|.
-/
noncomputable section
namespace SC.Rigidity
open scoped InnerProductSpace
open Finset
variable {d : ℕ}

lemma quad (X Y : Idx d → V d) (a b : Idx d → ℝ) :
    ⟪∑ i, a i • X i, ∑ j, b j • Y j⟫_ℝ =
      ∑ i, ∑ j, a i * b j * ⟪X i, Y j⟫_ℝ := by
  rw [sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma quad_bound (a : Idx d → ℝ) (b k : ℝ) :
    (∑ i, ∑ j, |a i| * |a j| * (b + if i = j then k else 0)) =
      b * (∑ i, |a i|)^2 + k * ∑ i, (a i)^2 := by
  simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq,
    mem_univ, if_true, ← sq, sq_abs]
  rw [mul_sum]
  congr 1
  · simp only [← sum_mul, ← mul_sum]
    ring
  · exact sum_congr rfl fun _ _ => mul_comm _ _

lemma bessel (X : Idx d → V d) (z : V d) (b k c : ℝ)
    (hb : 0 ≤ b) (hc : 2 * (m d * b + k) ≤ c)
    (h : ∀ i j, ⟪X i, X j⟫_ℝ ≤ b + if i = j then k else 0) :
    (∑ i, ⟪X i, z⟫_ℝ^2) ≤ c * ⟪z, z⟫_ℝ := by
  let a := fun i => ⟪X i, z⟫_ℝ
  let v := ∑ i, a i • X i
  have h1 : ⟪v,v⟫_ℝ + ⟪∑ i, |a i| • X i, ∑ i, |a i| • X i⟫_ℝ ≤
      2 * (b * (∑ i, |a i|)^2 + k * ∑ i, (a i)^2) := by
    unfold v
    rw [quad, quad, ← quad_bound, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun j _ => ?_
    have he : |a i * a j| = |a i| * |a j| := abs_mul _ _
    have hl := neg_abs_le (a i * a j)
    have hu := le_abs_self (a i * a j)
    rw [he] at hl hu
    have hk : 0 ≤ b + if i = j then k else 0 := by
      by_cases hij : i = j
      · subst j
        exact (real_inner_self_nonneg.trans (h i i))
      · simpa [hij] using hb
    linarith only [mul_le_mul_of_nonneg_right (h i j) (show 0 ≤ a i * a j + |a i| * |a j| by linarith),
      mul_le_mul_of_nonneg_right hu hk]
  have h2 : ⟪v,v⟫_ℝ ≤ c * ∑ i, (a i)^2 := by
    have hnn : 0 ≤ ∑ i, (a i)^2 := sum_nonneg fun i _ => sq_nonneg _
    linarith only [h1, show 0 ≤ ⟪∑ i, |a i| • X i, ∑ i, |a i| • X i⟫_ℝ from real_inner_self_nonneg,
      mul_le_mul_of_nonneg_left (abs_sum_sq a) hb, mul_le_mul_of_nonneg_right hc hnn]
  have h3 : ⟪v,z⟫_ℝ = ∑ i, (a i)^2 := by
    simp only [v, sum_inner, real_inner_smul_left, a, sq]
  have h4 := (real_inner_mul_inner_self_le v z).trans
    (mul_le_mul_of_nonneg_right h2 real_inner_self_nonneg)
  rw [h3] at h4
  change (∑ i, (a i)^2) ≤ _
  by_cases hz : (∑ i, (a i)^2) = 0
  · have hge : 0 ≤ b + k := by
      simpa only [if_true] using
        (real_inner_self_nonneg.trans (h 0 0))
    have hmk : 0 ≤ m d * b + k := by nlinarith [m_ge d]
    exact hz.trans_le <| mul_nonneg (by linarith) real_inner_self_nonneg
  · have hp := lt_of_le_of_ne (sum_nonneg (s := univ)
      (f := fun i => a i ^ 2) (fun _ _ => sq_nonneg _)) (Ne.symm hz)
    apply le_of_mul_le_mul_left _ hp
    linarith only [h4]

namespace Pair
variable (p : Pair d)

lemma besselX (z : V d) : (∑ i, ⟪p.X i,z⟫_ℝ^2) ≤ 4.01 * ⟪z,z⟫_ℝ := by
  apply bessel _ _ p.σ 1 _ p.σ_pos.le (by linarith [p.mσ])
  intro i j
  by_cases hij : i = j
  · subst j; rw [p.hX, if_pos rfl]; linarith [p.σ_pos]
  · simpa [hij, σ] using p.hXX i j hij

lemma besselY (z : V d) : (∑ i, ⟪p.Y i,z⟫_ℝ^2) ≤ 4.01 * ⟪z,z⟫_ℝ := by
  apply bessel _ _ p.σ 1 _ p.σ_pos.le (by linarith [p.mσ])
  intro i j
  by_cases hij : i = j
  · subst j; rw [p.hY, if_pos rfl]; linarith [p.σ_pos]
  · simpa [hij, σ] using p.hYY i j hij

lemma besselU (z : V d) : (∑ i, ⟪p.U i,z⟫_ℝ^2) ≤ 2.01 * ⟪z,z⟫_ℝ := by
  apply bessel _ _ p.σ (256 * p.r) _ p.σ_pos.le (by linarith [p.mσ, p.hr])
  intro i j
  by_cases hij : i = j
  · subst j; rw [if_pos rfl]
    exact (p.e_le i).trans (le_add_of_nonneg_left p.σ_pos.le)
  · simpa [hij] using p.UU i j hij

lemma WW (i j : Idx d) :
    |⟪p.W i,p.W j⟫_ℝ| + ⟪p.U i,p.U j⟫_ℝ ≤ p.σ + if i = j then 1 else 0 := by
  rw [← le_sub_iff_add_le, abs_le]
  simp only [W, U, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
    inner_sub_right, inner_add_left, inner_add_right]
  by_cases h : i = j
  · subst j
    simp only [p.hX, p.hY, if_true, real_inner_comm (p.X i) (p.Y i)]
    constructor <;> linarith [p.σ_pos, p.he i, p.hr]
  · rw [if_neg h]
    have := p.hYX i j h
    unfold σ at *
    constructor <;> linarith [p.hXX i j h, p.hYY i j h, p.hXY i j h]

lemma W_bound (a : Idx d → ℝ) :
    ⟪∑ i, a i • p.W i, ∑ i, a i • p.W i⟫_ℝ ≤ 2.01 * ∑ i, a i^2 := by
  have h1 : ⟪∑ i, a i • p.W i, ∑ i, a i • p.W i⟫_ℝ +
      ⟪∑ i, |a i| • p.U i, ∑ i, |a i| • p.U i⟫_ℝ ≤
      p.σ * (∑ i, |a i|)^2 + 1 * ∑ i, (a i)^2 := by
    rw [quad, quad, ← quad_bound, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have h := le_abs_self (a i * a j * ⟪p.W i,p.W j⟫_ℝ)
    rw [abs_mul, abs_mul] at h
    linarith only [h, mul_le_mul_of_nonneg_left (p.WW i j)
      (mul_nonneg (abs_nonneg (a i)) (abs_nonneg (a j)))]
  have hnn : 0 ≤ ∑ i, (a i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [h1, show 0 ≤ ⟪∑ i, |a i| • p.U i, ∑ i, |a i| • p.U i⟫_ℝ from
    real_inner_self_nonneg, mul_le_mul_of_nonneg_left (abs_sum_sq a) p.σ_pos.le,
    mul_le_mul_of_nonneg_right p.mσ hnn, hnn]

end Pair
end SC.Rigidity
