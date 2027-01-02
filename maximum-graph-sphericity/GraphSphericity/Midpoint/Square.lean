import GraphSphericity.Midpoint.Absolute

/-! # Completing the square in the estimate for the pair differences -/

noncomputable section
namespace GS.Midpoint
open EndStatement GS.Odd
open scoped RealInnerProductSpace

variable {s γ p : ℝ}

private theorem complete_square {U W X : ℝ} (hs : 0 < s) (hg : 0 ≤ γ)
    (hu : 0 ≤ U) (hw : 0 ≤ W) (hx : 4*X = U^2-W^2)
    (hb : U ≤ 2*√(2*s*γ) + W*√(1+2*γ)) :
    √(X+s) ≤ √(s*(1+2*γ)) + √(γ/2)*W := by
  have h₁ := Real.sq_sqrt (by positivity : 0 ≤ 2*s*γ)
  have h₂ := Real.sq_sqrt (by positivity : 0 ≤ 1+2*γ)
  have h₃ := Real.sq_sqrt (by positivity : 0 ≤ s*(1+2*γ))
  have h₄ := Real.sq_sqrt (by positivity : 0 ≤ γ/2)
  have hc : √(2*s*γ)*√(1+2*γ) = 2*√(s*(1+2*γ))*√(γ/2) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,mul_pow,h₁,h₂,h₃,h₄]
    ring
  have ht := pow_le_pow_left₀ hu hb 2
  rw [add_sq,mul_pow,mul_pow,h₁,h₂] at ht
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [add_sq,mul_pow,h₃,h₄]
  linarith only [ht,hx,congrArg (· * W) hc]

namespace Witness
variable {d M k : ℕ} {c : Fin M → ℝ} {μ : ℝ} (w : Witness c s μ d k)

/-- Remove the common scale √(1-s) to put the inequality in terms of p. -/
theorem scaled (hs : 0 < s) (hs' : s < 1) (he : s/(1-s) = p)
    (hg : 0 ≤ γ) (hγ : 2*γ*μ = s*k) :
    √(∑ i, c i * w.q i^2) ≤ √(p*(1+2*γ)) + √γ * ∑ i, w.q i * √(C p - c i) := by
  have hx : 4 * (-⟪w.x,w.z⟫) = ‖w.x-w.z‖^2 - ‖w.x+w.z‖^2 := by
    simp only [← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,inner_sub_left,
      inner_sub_right,real_inner_comm w.x w.z]
    ring
  have hb := complete_square hs hg (norm_nonneg _) (norm_nonneg _) hx (w.diff_bound hs hg hγ)
  have ht := sub_pos.mpr hs'
  have h₁ : √(s*(1+2*γ)) = √(1-s)*√(p*(1+2*γ)) := by
    rw [← Real.sqrt_mul ht.le,← mul_assoc,mul_comm (1-s),← (div_eq_iff ht.ne').mp he]
  have h₂ : √(γ/2)*√(2*(1-s)) = √(1-s)*√γ := by
    rw [← Real.sqrt_mul (by positivity),← Real.sqrt_mul ht.le]
    ring_nf
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr ht)
  rw [← Real.sqrt_mul ht.le,mul_add,← h₁,← mul_assoc,← h₂,mul_assoc]
  exact (Real.sqrt_le_sqrt w.paired_bound).trans
    (hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (w.sum_bound hs' he)
      (Real.sqrt_nonneg _))))

end Witness
end GS.Midpoint
