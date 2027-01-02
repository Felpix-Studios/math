import SphericalCodes.Pairing.Removal
import SphericalCodes.Spectral.Shift

/-! # Loss of the half-difference under projection -/

noncomputable section
namespace SC.Selection
open Matrix Finset EndStatement Submodule
open scoped RealInnerProductSpace
variable {d l : ℕ} {s : ℝ} {Y : Fin l → Space d}

lemma lin_bound (h : Code Y s) (hs : 0 < s) (hs' : s < 1)
    (u : Fin l → ℝ) :
    ‖lin Y u‖^2 ≤ 2 * (1 + l*s) * ∑ i, u i ^ 2 := by
  have H := Spectral.gram_le_dot hs hs' (Matrix.posSemidef_gram ℝ Y) h.1 h.2 u
  have he : u ⬝ᵥ ((Matrix.gram ℝ Y) *ᵥ u) = ‖lin Y u‖^2 := by
    have e : centered Y 0 = Matrix.gram ℝ Y := by ext; simp [centered,gram_apply]
    simpa [e, real_inner_self_eq_norm_sq] using form (s := 0) Y u u
  rw [he, Fintype.card_fin, show u ⬝ᵥ u = ∑ i, u i^2 by simp [dotProduct,sq]] at H
  apply H.trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  have hf : (1-s) * (1+l*(s/(1-s))) = 1-s+l*s := by field_simp [(sub_pos.mpr hs').ne']
  linarith

lemma frame_bound (h : Code Y s) (hs : 0 < s) (hs' : s < 1) (v : Space d) :
    ∑ i, ⟪Y i,v⟫ ^ 2 ≤ 2 * (1+l*s) * ‖v‖^2 := by
  let u := fun i => ⟪Y i,v⟫
  have he : ⟪lin Y u,v⟫ = ∑ i, u i ^ 2 := by simp [lin, sum_inner, real_inner_smul_left,u,sq]
  have hh := abs_real_inner_le_norm (lin Y u) v
  have hu : 0 ≤ ∑ i, u i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [he, abs_of_nonneg hu] at hh
  have h1 := mul_le_mul_of_nonneg_right (lin_bound h hs hs' u) (sq_nonneg ‖v‖)
  change ∑ i, u i^2 ≤ _
  by_cases hz : (∑ i, u i ^ 2) = 0
  · rw [hz]; positivity
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hu (Ne.symm hz))
  nlinarith only [pow_le_pow_left₀ hu hh 2, h1]

lemma Block.loss (B : Block Y s) (hs' : s < 1) {u w : Space d}
    (h : ∀ j, |⟪Y j,w⟫| ≤ s - ⟪Y j,u⟫) :
    ‖(span ℝ (Set.range Y)).starProjection w‖^2 ≤ 100 * (‖u‖^2 + l*s^2) := by
  let R := span ℝ (Set.range Y)
  let y := R.starProjection w
  have hy := R.starProjection_apply_mem w
  obtain ⟨a,ha⟩ := (mem_span_range_iff_exists_fun ℝ).mp hy
  have hlo := B.low a
  change lin Y a = y at ha
  rw [ha] at hlo
  have h0 : ⟪y,w⟫ = ‖y‖^2 := by
    have h' : ⟪y,w-y⟫ = 0 := (mem_orthogonal R _).mp (sub_starProjection_mem_orthogonal w) y hy
    rwa [inner_sub_right, real_inner_self_eq_norm_sq, sub_eq_zero] at h'
  have h1 : ‖y‖^2 = ∑ i, a i * ⟪Y i,w⟫ := by
    rw [←h0, ←ha,lin,sum_inner]
    simp only [real_inner_smul_left]
  have h2 : ‖y‖^2 ≤ 0.2 * (∑ i, a i ^ 2) + 2 * (∑ i, ⟪Y i,w⟫ ^ 2) := by
    rw [h1, mul_sum, mul_sum, ←sum_add_distrib]
    apply sum_le_sum
    intro i _
    nlinarith [sq_nonneg (a i - 3 * ⟪Y i,w⟫)]
  have h3 : ∑ j, ⟪Y j,w⟫^2 ≤ l*(2*s^2) + 2*(∑ j, ⟪Y j,u⟫^2) := by
    calc
      _ ≤ ∑ j, (2*s^2 + 2*⟪Y j,u⟫^2) := by
        apply sum_le_sum
        intro j _
        have hu := pow_le_pow_left₀ (abs_nonneg _) (h j) 2
        rw [sq_abs] at hu
        nlinarith [sq_nonneg (s + ⟪Y j,u⟫)]
      _ = _ := by simp [sum_add_distrib, mul_sum]
  have h4 := frame_bound B.h B.hs hs' u
  change ‖y‖ ^ 2 ≤ _
  nlinarith only [hlo, h2, h3, h4, mul_le_mul_of_nonneg_right B.hl (sq_nonneg ‖u‖),
    sq_nonneg ‖u‖, mul_nonneg (Nat.cast_nonneg (α:=ℝ) l) (sq_nonneg s)]

end SC.Selection
