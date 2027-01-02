import EndStatement
import SphericalCodes.Spectral.Spectrum

/-! # Directions supplied by the unpaired columns

The second moment forces more than half the eigenvalues above 1/10.
On the corresponding subspace the columns have a bounded right inverse.
-/

noncomputable section
namespace SC.Spectral
open Matrix Finset EndStatement
open scoped RealInnerProductSpace

private theorem high_count {b : ℕ} {G : Matrix (Fin b) (Fin b) ℝ} (hG : G.IsHermitian)
    (hdiag : ∀ i, G i i = 1) (htr : trace (G * G) ≤ (1.79 : ℝ) * b) (hb : 0 < b) :
    b / 2 + 1 ≤ #{i | 0.1 < hG.eigenvalues i} := by
  let e := hG.eigenvalues
  have ht : (∑ i, e i) = b := by
    rw [← trace_eig hG, trace_sum]
    simp [hdiag]
  have ht' : (∑ i, e i ^ 2) ≤ (1.79 : ℝ) * b := by rwa [← trace_sq hG]
  have hi (i : Fin b) :
      3.8 * e i ≤ e i ^ 2 + 0.38 + (if 0.1 < e i then (3.23 : ℝ) else 0) := by
    split <;> nlinarith [sq_nonneg (e i - 1.9)]
  have h := sum_le_sum (s := univ) fun i _ => hi i
  simp only [sum_add_distrib, ← Finset.mul_sum, ← sum_filter, sum_const, nsmul_eq_mul,
    card_univ, Fintype.card_fin, ht] at h
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hc : b < 2 * #{i | 0.1 < e i} := by
    exact_mod_cast (show (b : ℝ) < 2 * #{i | 0.1 < e i} by linarith only [h, ht', hb'])
  change _ ≤ #{i | 0.1 < e i}
  omega

theorem combination_norm {ι : Type*} [Fintype ι] {d : ℕ} (Y : ι → Space d) (g : ι → ℝ) :
    ‖(Fintype.linearCombination ℝ Y) g‖ ^ 2 = g ⬝ᵥ (gram ℝ Y *ᵥ g) := by
  rw [← real_inner_self_eq_norm_sq, Fintype.linearCombination_apply, sum_inner]
  simp only [real_inner_smul_left, inner_sum, real_inner_smul_right, mulVec, dotProduct, gram_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- An eigenvalue threshold gives a subspace with bounded coefficients. -/
theorem span_threshold {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} (Y : ι → Space d)
    (a : ℝ) (ha : 0 < a) :
    ∃ F : Submodule ℝ (Space d),
      #{i | a < (posSemidef_gram ℝ Y).isHermitian.eigenvalues i} = Module.finrank ℝ F ∧
      ∀ w ∈ F, ∃ g : ι → ℝ, (∑ i, g i • Y i) = w ∧ a * (g ⬝ᵥ g) ≤ ‖w‖ ^ 2 := by
  let G := gram ℝ Y
  let hG : G.IsHermitian := (posSemidef_gram ℝ Y).isHermitian
  let e : {i // a < hG.eigenvalues i} → ι := Subtype.val
  let A := (basisMat hG).submatrix id e
  have hA : Aᵀ * A = 1 := by
    unfold A
    rw [transpose_submatrix, ← submatrix_mul _ _ e id e Function.bijective_id, basis_left,
      submatrix_one e Subtype.val_injective]
  have hAG : Aᵀ * G * A = diagonal (hG.eigenvalues ∘ e) := by
    rw [← submatrix_diagonal _ e Subtype.val_injective, ← basis_diag hG,
      submatrix_mul _ _ e id e Function.bijective_id, submatrix_mul _ _ e id id Function.bijective_id]
    rfl
  let L := (Fintype.linearCombination ℝ Y).comp A.mulVecLin
  have hn (x : {i // a < hG.eigenvalues i} → ℝ) :
      (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ x := by
    have h := congrArg (fun B => x ⬝ᵥ (B *ᵥ x)) hA
    rwa [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, one_mulVec] at h
  have hl (x : {i // a < hG.eigenvalues i} → ℝ) : a * (x ⬝ᵥ x) ≤ ‖L x‖ ^ 2 := by
    rw [show L x = Fintype.linearCombination ℝ Y (A *ᵥ x) from rfl, combination_norm]
    have h := congrArg (fun B => x ⬝ᵥ (B *ᵥ x)) hAG
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at h
    change a * _ ≤ (A *ᵥ x) ⬝ᵥ (G *ᵥ (A *ᵥ x))
    rw [h, dotProduct, dotProduct, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mulVec_diagonal]
    nlinarith only [mul_le_mul_of_nonneg_right (show a ≤ (hG.eigenvalues ∘ e) i from
      i.property.le) (sq_nonneg (x i))]
  have hi : Function.Injective L := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x hx => ?_)
    have h := hl x
    rw [hx, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
    exact dotProduct_self_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h ha) (dot_self_nn x))
  refine ⟨L.range, ?_, fun w hw => ?_⟩
  · rw [LinearMap.finrank_range_of_inj hi, Module.finrank_pi, Fintype.card_subtype]
  obtain ⟨x,rfl⟩ := hw
  exact ⟨A *ᵥ x, (Fintype.linearCombination_apply ℝ Y _).symm, by rw [hn]; exact hl x⟩

theorem unpaired_span {b d : ℕ} (Y : Fin b → Space d) (hdiag : ∀ i, ⟪Y i,Y i⟫ = 1)
    (htr : trace (gram ℝ Y * gram ℝ Y) ≤ (1.79 : ℝ) * b) (hb : 0 < b) (_he : Even b) :
    ∃ F : Submodule ℝ (Space d), b/2+1 ≤ Module.finrank ℝ F ∧
      ∀ w ∈ F, ∃ g : Fin b → ℝ, (∑ i, g i • Y i) = w ∧
        (∑ i, |g i|)^2 ≤ (10*b : ℝ) * ‖w‖^2 := by
  obtain ⟨F,hF,hrep⟩ := span_threshold Y 0.1 (by norm_num)
  refine ⟨F, ?_, fun w hw => ?_⟩
  · rw [← hF]
    exact high_count _ hdiag htr hb
  obtain ⟨g,hg,hn⟩ := hrep w hw
  refine ⟨g,hg,?_⟩
  have hs : (∑ i, |g i|)^2 ≤ (b : ℝ) * (g ⬝ᵥ g) := by
    simpa only [Fintype.card_fin, dotProduct, ← sq, sq_abs] using sum_sq_bound fun i => |g i|
  linarith only [hs, mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) b)]

end SC.Spectral
