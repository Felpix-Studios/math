import SphericalCodes.Reciprocal.Multiplier

/-! # Error and inverse estimates for matched codes -/
noncomputable section
namespace SC.Reciprocal
open Matrix SC.Rigidity SC.Constructions Finset
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {d : ℕ} (p : Pair d)

lemma small_error (hd : (10:ℝ)^15 ≤ m d) (hτ : m d * p.τ ≤ 1 / 10^15)
    (hr : m d * p.r ≤ 4) (hB : p.B ≤ 101) :
    p.r * p.B₀ ≤ 0.0000205 ∧
    ‖p.E‖ ≤ 300 * min (m d^2 * p.τ) (Real.sqrt (m d * p.τ)) := by
  have hm : 0 < m d := by linarith
  have hξ := p.Ξ_upper
  have h1 : p.B₀ ≤ 2 * (m d^2 * p.τ) := by
    have h2 : 1/2 + 2000000000 / m d ≤ 1 := by
      rw [← le_sub_iff_add_le',div_le_iff₀ hm]
      linarith
    rw [Pair.B₀]
    linarith only [hξ,(p.stable hd hτ hr hB).2.1,mul_le_mul_of_nonneg_right h2 p.Ξ_nn]
  have h3 : p.r * p.B₀ ≤ 8 * (m d * p.τ) := by
    linarith only [mul_le_mul_of_nonneg_left h1 p.r_pos.le,
      mul_le_mul_of_nonneg_right hr (mul_nonneg hm.le p.ht)]
  refine ⟨by linarith only [h3,hτ],?_⟩
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 300)]
  apply le_min
  · linarith only [norm_mass p.E,p.E_mass,h1,p.B₀_nn]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (mul_nonneg hm.le p.ht)]
    linarith only [norm_cap p.E p.E_abs,mul_le_mul_of_nonneg_left p.E_mass p.r_pos.le,
      h3,mul_nonneg hm.le p.ht]

lemma inverse_error (hsmall : p.r * p.B₀ ≤ 0.0000205)
    {L : Matrix (Idx d) (Idx d) ℝ} (hL : p.Solves L) : ‖L‖ ≤ 2 * ‖p.E‖ := by
  have h1 : ‖p.E‖^2 ≤ 0.18 := by rw [frob_sq]; exact p.E_sq hsmall
  have h2 : ‖p.E‖ ≤ 0.45 := by nlinarith
  have h3 : w d • L = p.E + p.E * L := by ext i j; exact hL i j
  have h4 := norm_add_le p.E (p.E * L)
  rw [← h3,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith [p.w_low] : 0 < w d)] at h4
  linarith only [norm_mul_le p.E L,mul_le_mul_of_nonneg_right p.w_low (norm_nonneg L),
    mul_le_mul_of_nonneg_right h2 (norm_nonneg L),h4,norm_nonneg L]

def cross (X Y : Idx d → V d) : Matrix (Idx d) (Idx d) ℝ :=
  .of fun i j => ⟪X i,Y j⟫

lemma error_eq : cross p.X p.Y + w d • proj (Idx d) = p.E := by
  have hm : 0 < m d := zero_lt_one.trans_le (m_ge d)
  have he : w d * (m d)⁻¹ = s d := by rw [← ms]; field_simp
  ext i j
  simp only [cross,Pair.E,Matrix.of_apply,proj,Matrix.add_apply,Matrix.smul_apply,
    Matrix.sub_apply,one_apply,avg_apply,Rigidity.card,smul_eq_mul,mul_sub,he]
  split <;> ring

lemma product_eq (hsmall : p.r * p.B₀ ≤ 0.0000205)
    {L : Matrix (Idx d) (Idx d) ℝ} (hL : p.Solves L) :
    gram ℝ p.X * gram ℝ p.Y - (w d)^2 • proj (Idx d) =
      -(gram ℝ p.X * Lᵀ * gram ℝ p.Y) - w d • p.E := by
  rw [← error_eq,smul_add,smul_smul,← sq]
  suffices h : gram ℝ p.X * gram ℝ p.Y + gram ℝ p.X * Lᵀ * gram ℝ p.Y =
      -(w d • cross p.X p.Y) by
    rw [eq_sub_iff_add_eq.mpr h]; abel
  ext i j
  have h := p.ambient hsmall hL (p.X i) (p.Y j) 0 0
  simp only [add_zero,mul_zero,real_inner_comm (p.X i)] at h
  simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.neg_apply,Matrix.smul_apply,
    gram_apply,cross,Matrix.of_apply,smul_eq_mul,transpose_apply,sum_mul]
  rw [← h]
  congr 1
  · exact sum_congr rfl fun _ _ => mul_comm _ _
  · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma centered_eq (hsmall : p.r * p.B₀ ≤ 0.0000205)
    {L : Matrix (Idx d) (Idx d) ℝ} (hL : p.Solves L) :
    gram ℝ p.X * avg (Idx d) = -(gram ℝ p.X * Lᵀ * avg (Idx d)) ∧
    gram ℝ p.Y * avg (Idx d) = -(gram ℝ p.Y * L * avg (Idx d)) := by
  constructor
  · ext i j
    have h := p.ambient hsmall hL (p.X i) 0 0 1
    simp only [inner_zero_right,zero_add,one_mul,add_zero,mul_zero,zero_mul,neg_zero,
      real_inner_comm (p.X i)] at h
    simp only [Matrix.mul_apply,Matrix.neg_apply,gram_apply,avg_apply,transpose_apply,← sum_mul]
    rw [← neg_mul]
    congr 1
    apply eq_neg_iff_add_eq_zero.mpr
    simpa only [mul_comm] using h
  · ext i j
    have h := p.ambient hsmall hL 0 (p.Y i) 1 0
    simp only [inner_zero_right,zero_add,add_zero,mul_one,mul_zero,neg_zero,
      real_inner_comm (p.Y i)] at h
    simp only [Matrix.mul_apply,Matrix.neg_apply,gram_apply,avg_apply,← sum_mul]
    rw [← neg_mul]
    congr 1
    apply eq_neg_iff_add_eq_zero.mpr
    rw [sum_comm (f := fun k l => ⟪p.Y i,p.Y l⟫ * L l k)]
    simpa only [mul_comm] using h

lemma product_bounds (hsmall : p.r * p.B₀ ≤ 0.0000205) :
    ‖gram ℝ p.X * gram ℝ p.Y - (w d)^2 • proj (Idx d)‖ ≤ 51 * ‖p.E‖ ∧
    ‖gram ℝ p.X * avg (Idx d)‖ ≤ 10 * ‖p.E‖ ∧
    ‖gram ℝ p.Y * avg (Idx d)‖ ≤ 10 * ‖p.E‖ := by
  obtain ⟨L,hL⟩ := p.exists_L hsmall
  have hl := inverse_error p hsmall hL
  have hx : ‖gram ℝ p.X * Lᵀ‖ ≤ 10 * ‖p.E‖ := by
    have h := gram_left _ p.besselX Lᵀ
    rw [frobenius_norm_transpose] at h
    linarith only [hl,h]
  have hy : ‖gram ℝ p.Y * L‖ ≤ 10 * ‖p.E‖ := by
    linarith only [hl,gram_left _ p.besselY L]
  refine ⟨?_,?_,?_⟩
  · rw [product_eq p hsmall hL]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith [p.w_low] : 0 < w d)]
    linarith only [hx,gram_right _ p.besselY (gram ℝ p.X * Lᵀ),
      mul_le_mul_of_nonneg_right (show w d ≤ 1 by unfold w; linarith [s_pos d]) (norm_nonneg p.E)]
  · rw [(centered_eq p hsmall hL).1,norm_neg]
    refine (norm_mul_le _ _).trans ?_
    rw [norm_avg,mul_one]
    exact hx
  · rw [(centered_eq p hsmall hL).2,norm_neg]
    refine (norm_mul_le _ _).trans ?_
    rw [norm_avg,mul_one]
    exact hy

end SC.Reciprocal
