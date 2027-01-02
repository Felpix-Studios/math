import SphericalCodes.Growth.Rank
import SphericalCodes.Pairing.Endpoints
import SphericalCodes.Pairing.Projected

/-! # Applying the rank estimate to a matched code -/

noncomputable section
namespace SC.Growth

open EndStatement Finset Module Real
open scoped RealInnerProductSpace

variable {d n m b k : ℕ} {s δ : ℝ} {x : Fin n → Space d}
variable (P : Pairing x δ m b)

lemma center_bound (h : Code x s) (i : Fin m) : ‖P.U i‖^2 ≤ δ / 2 := by
  linarith [P.center h i, P.xy i]

lemma center_off (h : Code x s) (i j : Fin m) (hij : i ≠ j) :
    ⟪P.U i, P.U j⟫ ≤ s := by
  have h1 : ⟪P.X i, P.X j⟫ ≤ s := P.endpoint_le h i j hij true true
  have h2 : ⟪P.X i, P.Y j⟫ ≤ s := P.endpoint_le h i j hij true false
  have h3 : ⟪P.Y i, P.X j⟫ ≤ s := P.endpoint_le h i j hij false true
  have h4 : ⟪P.Y i, P.Y j⟫ ≤ s := P.endpoint_le h i j hij false false
  simp only [Pairing.U, real_inner_smul_left, real_inner_smul_right, inner_add_left,
    inner_add_right]
  linarith

private lemma difference_off (T : Space d →ₗ[ℝ] Space d) (i j : Fin m) {q : ℝ}
    (h : ∀ a a', ⟪T (P.endpoint i a), T (P.endpoint j a')⟫ ≤ q) :
    |⟪T (P.W i), T (P.W j)⟫| ≤ q - ⟪T (P.U i), T (P.U j)⟫ := by
  have h1 : ⟪T (P.X i), T (P.X j)⟫ ≤ q := h true true
  have h2 : ⟪T (P.X i), T (P.Y j)⟫ ≤ q := h true false
  have h3 : ⟪T (P.Y i), T (P.X j)⟫ ≤ q := h false true
  have h4 : ⟪T (P.Y i), T (P.Y j)⟫ ≤ q := h false false
  simp only [Pairing.U, Pairing.W, map_smul, map_add, map_sub, real_inner_smul_left,
    real_inner_smul_right,inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma pair_norm (h : Code x s) (i : Fin m) :
    1 - ‖P.W i‖ ^ 2 = ‖P.U i‖ ^ 2 := by
  have hx : ⟪P.X i, P.X i⟫ = 1 := h.1 _
  have hy : ⟪P.Y i, P.Y i⟫ = 1 := h.1 _
  simp only [← real_inner_self_eq_norm_sq, Pairing.W, Pairing.U, real_inner_smul_left,
    real_inner_smul_right, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    hx, hy]
  ring

private lemma orth_loss (R : Submodule ℝ (Space d)) (w : Space d) :
    ‖Rᗮ.starProjection w‖ ^ 2 = ‖w‖ ^ 2 - ‖R.starProjection w‖ ^ 2 := by
  have hz := (R.mem_orthogonal _).mp (Rᗮ.starProjection_apply_mem w) _
    (R.starProjection_apply_mem w)
  rw [Submodule.starProjection_orthogonal_val, inner_sub_right] at hz
  rw [Submodule.starProjection_orthogonal_val]
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    real_inner_comm w (R.starProjection w)]
  linarith only [hz, real_inner_comm w (R.starProjection w)]

/-- Full nullity of the map whose columns are the projected differences. -/
def nullity {P : Pairing x δ m b} (Y : Projected P s) :=
  finrank ℝ (LinearMap.ker (Fintype.linearCombination ℝ
    (fun i => Y.Rᗮ.starProjection (P.W i))))

/-- Rank test retaining every relation among the projected differences. -/
theorem projected_rank_full (h : Code x s) (Y : Projected P s) (hn : n = 2*d+k)
    (hk : 1 ≤ k) (hs : 0 < s) (hδ : 0 < δ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hb : 80*b*s ≤ a^2) :
    (k+1)/2 ≤ nullity Y ∧
    ((1-a) - (1+a) * (2 * (101*δ + 100*b*s^2) +
      2 * √(ceiling s a * ∑ i, ‖P.U i‖ ^ 2))) * √(nullity Y:ℝ) ≤
      (1+a) * (ceiling s a * m) := by
  let T := Y.Rᗮ.starProjection.toLinearMap
  have hdim : finrank ℝ Y.Rᗮ + (k+1)/2 ≤ Fintype.card (Fin m) := by
    have ht := Y.R.finrank_add_finrank_orthogonal
    rw [Y.dim, finrank_euclideanSpace_fin] at ht
    rw [Fintype.card_fin]
    have := P.count
    omega
  have hM : s * Y.M ≤ a := by
    have h1 : (0:ℝ) ≤ b * s := by positivity
    linarith only [mul_le_mul_of_nonneg_left Y.Mle hs.le, h1, hb,
      mul_le_mul_of_nonneg_left ha' ha.le]
  have hv : 8*s*‖Y.v‖^2 ≤ a^2 := by
    linarith only [mul_le_mul_of_nonneg_left Y.vle hs.le, hb]
  have he (i : Fin m) : ‖P.U i‖ ^ 2 ≤ 101*δ + 100*b*s^2 := by
    linarith [center_bound P h i, show (0:ℝ) ≤ 100*b*s^2 by positivity]
  have he₀ (i : Fin m) : ‖T (P.U i)‖ ^ 2 ≤ ‖P.U i‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (Y.Rᗮ.norm_starProjection_apply_le _) _
  have herr (i : Fin m) : |1 - ‖P.W i‖ ^ 2| ≤ 101*δ + 100*b*s^2 := by
    rw [pair_norm P h, abs_of_nonneg (sq_nonneg _)]
    exact he i
  have herr₀ (i : Fin m) : |1 - ‖T (P.W i)‖ ^ 2| ≤ 101*δ + 100*b*s^2 := by
    change |1 - ‖Y.Rᗮ.starProjection (P.W i)‖ ^ 2| ≤ _
    rw [orth_loss, ← sub_add, pair_norm P h, abs_of_nonneg (by positivity)]
    linarith only [Y.loss i, center_bound P h i, hδ]
  have hoff₀ (i j : Fin m) (hij : i ≠ j) :
      |⟪T (P.W i), T (P.W j)⟫| ≤ s * Y.t i * Y.t j - ⟪T (P.U i), T (P.U j)⟫ := by
    apply difference_off P
    intro a a'
    simpa only [T, ContinuousLinearMap.coe_coe, Submodule.starProjection_orthogonal_val] using
      Y.offdiag i j hij a a'
  have hoff (i j : Fin m) (hij : i ≠ j) : |⟪P.W i, P.W j⟫| ≤ s - ⟪P.U i, P.U j⟫ :=
    difference_off P LinearMap.id i j (P.endpoint_le h i j hij)
  let W := fun i => T (P.W i)
  let V := Submodule.span ℝ (Set.range W)
  have hr : finrank ℝ V + nullity Y = Fintype.card (Fin m) := by
    have hdim' := (Fintype.linearCombination ℝ W).finrank_range_add_finrank_ker
    rw [Fintype.range_linearCombination,finrank_pi] at hdim'
    exact hdim'
  have hle : V ≤ Y.Rᗮ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact Y.Rᗮ.starProjection_apply_mem _
  have hh : (k+1)/2 ≤ nullity Y := by
    have := Submodule.finrank_mono hle
    omega
  refine ⟨hh,?_⟩
  simpa only [Fintype.card_fin] using weighted_rank (W₀ := fun i => T (P.W i))
    (U₀ := fun i => T (P.U i)) (by omega) hr.le
    (fun i => Submodule.subset_span ⟨i,rfl⟩) hs ha ha' Y.Mnn hM hv Y.teq Y.tge
    he he₀ herr herr₀ hoff hoff₀

/-- Rank test, with the weights and dimension furnished by Section 5. -/
theorem projected_rank (h : Code x s) (Y : Projected P s) (hn : n = 2*d+k)
    (hk : 1 ≤ k) (hs : 0 < s) (hδ : 0 < δ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hb : 80*b*s ≤ a^2) :
    ((1-a) - (1+a) * (2 * (101*δ + 100*b*s^2) +
      2 * √(ceiling s a * ∑ i, ‖P.U i‖ ^ 2))) * √(↑((k+1)/2 : ℕ) : ℝ) ≤
      (1+a) * (ceiling s a * m) := by
  obtain ⟨hr,ht⟩ := projected_rank_full P h Y hn hk hs hδ ha ha' hb
  have hl : (↑((k+1)/2 : ℕ) : ℝ) ≤ nullity Y := by exact_mod_cast hr
  let c := (1-a) - (1+a) * (2 * (101*δ + 100*b*s^2) +
    2 * √(ceiling s a * ∑ i, ‖P.U i‖ ^ 2))
  rcases le_total 0 c with hc|hc
  · exact (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hl) hc).trans ht
  · exact (mul_nonpos_of_nonpos_of_nonneg hc (sqrt_nonneg _)).trans
      (by unfold ceiling; positivity)

end SC.Growth
