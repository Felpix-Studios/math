import SphericalCodes.Reciprocal.Centering

/-! # Controlling the square root of the normalized midpoint -/
noncomputable section
namespace SC.Reciprocal
open Matrix SC.Rigidity SC.Constructions
open scoped Matrix.Norms.Frobenius
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

lemma norm_half (A : Matrix ι ι ℝ) : ‖(1/2:ℝ) • A‖ = ‖A‖/2 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  ring

lemma inverse_scale (p : Pair d) (A : Matrix (Idx d) (Idx d) ℝ) :
    ‖(w d)⁻¹ • A‖ ≤ 2 * ‖A‖ := by
  have hw : 0 < w d := by linarith [p.w_low]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hw)]
  exact mul_le_mul_of_nonneg_right ((inv_le_iff_one_le_mul₀ hw).mpr (by linarith [p.w_low]))
    (norm_nonneg _)

lemma small_centering (p : Pair d) (hsmall : p.r * p.B₀ ≤ 0.0000205) :
    ‖raw p - centered (raw p)‖ ≤ 60 * ‖p.E‖ := by
  obtain ⟨_,hx,hy⟩ := product_bounds p hsmall
  refine (centered_norm (raw_symm p)).trans ?_
  rw [raw_eq,Matrix.smul_mul,Matrix.smul_mul,sub_mul,norm_half]
  have h := inverse_scale p (gram ℝ p.Y * avg _ - gram ℝ p.X * avg _)
  linarith only [h,norm_sub_le (gram ℝ p.Y * avg _) (gram ℝ p.X * avg _),hx,hy]

lemma shifted_mul (p : Pair d) :
    shifted p.X * shifted p.Y - 1 =
      (w d)⁻¹ • ((w d)⁻¹ • (gram ℝ p.X * gram ℝ p.Y - (w d)^2 • proj (Idx d))) +
      (w d)⁻¹ • (gram ℝ p.X * avg (Idx d) + avg (Idx d) * gram ℝ p.Y) := by
  have hw : w d ≠ 0 := by linarith [p.w_low]
  have h1 : (w d)⁻¹ • ((w d)⁻¹ • ((w d)^2 • proj (Idx d))) = proj (Idx d) := by
    rw [smul_smul,smul_smul,show (w d)⁻¹ * (w d)⁻¹ * (w d)^2 = 1 by field_simp,one_smul]
  rw [shifted,shifted,add_mul,mul_add,mul_add,mul_avg_of_row avg_row,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,
    smul_sub,smul_sub,h1,smul_add,proj]
  abel

lemma shifted_error (p : Pair d) (hsmall : p.r * p.B₀ ≤ 0.0000205) :
    ‖shifted p.X * shifted p.Y - 1‖ ≤ 244 * ‖p.E‖ := by
  obtain ⟨h,hx,hy⟩ := product_bounds p hsmall
  rw [← avg_norm_comm (gram_symm p.Y)] at hy
  rw [shifted_mul]
  refine (norm_add_le _ _).trans (add_le_add (inverse_scale p _) (inverse_scale p _) |>.trans ?_)
  linarith only [h,hx,hy,inverse_scale p (gram ℝ p.X * gram ℝ p.Y - (w d)^2 • proj (Idx d)),
    norm_add_le (gram ℝ p.X * avg _) (avg _ * gram ℝ p.Y)]

lemma symmetrize (A B : Matrix ι ι ℝ) :
    ((1/2:ℝ) • (A+B)) * ((1/2:ℝ) • (A+B)) -
      (1 + ((1/2:ℝ) • (B-A)) * ((1/2:ℝ) • (B-A))) =
      (1/2:ℝ) • ((A*B - 1) + (B*A - 1)) := by
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have h : (A+B)*(A+B) - (B-A)*(B-A) = (2:ℝ) • (A*B + B*A) := by
    rw [two_smul]
    noncomm_ring
  rw [add_comm 1,← sub_sub,← smul_sub,h,smul_smul,
    show (1/2:ℝ)*(1/2)*2 = 1/2 by norm_num]
  rw [show A*B - 1 + (B*A - 1) = A*B+B*A - (2:ℝ) • (1:Matrix ι ι ℝ) by rw [two_smul]; abel,
    smul_sub,smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,one_smul]

lemma midpoint_error (p : Pair d) (hsmall : p.r * p.B₀ ≤ 0.0000205) :
    ‖midpoint p - (1 + H (centered (raw p)))‖ ≤ 304 * ‖p.E‖ := by
  have h1 : ‖midpoint p - (1 + H (raw p))‖ ≤ 244 * ‖p.E‖ := by
    refine (sqrt_bound (midpoint_psd p) (raw_symm p)).trans ?_
    rw [midpoint,raw,symmetrize,norm_half]
    have h2 := shifted_error p hsmall
    have h3 := h2
    rw [← frobenius_norm_transpose,transpose_sub,transpose_mul,transpose_one,
      (shifted_symm p.X).eq,(shifted_symm p.Y).eq] at h3
    linarith only [h2,h3,norm_add_le (shifted p.X * shifted p.Y - 1) (shifted p.Y * shifted p.X - 1)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (1 + H (raw p)) _).trans ?_
  rw [add_sub_add_left_eq_sub]
  linarith only [h1,H_lipschitz (raw_symm p) (centered_symm (raw_symm p)),small_centering p hsmall]

lemma sides (p : Pair d) :
    shifted p.X = midpoint p - raw p ∧ shifted p.Y = midpoint p + raw p := by
  constructor
  · rw [midpoint,raw,← smul_sub,
      show shifted p.X + shifted p.Y - (shifted p.Y - shifted p.X) = (2:ℝ) • shifted p.X by
        rw [two_smul]; abel,smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,one_smul]
  · rw [midpoint,raw,← smul_add,
      show shifted p.X + shifted p.Y + (shifted p.Y - shifted p.X) = (2:ℝ) • shifted p.Y by
        rw [two_smul]; abel,smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,one_smul]

lemma side_bound (p : Pair d) (X : Idx d → V d) (A : Matrix (Idx d) (Idx d) ℝ) :
    ‖gram ℝ X - w d • A‖ ≤ ‖shifted X - (avg (Idx d) + A)‖ := by
  have hw : 0 < w d := by linarith [p.w_low]
  have hw' : w d ≤ 1 := by unfold w; linarith [s_pos d]
  rw [shifted,add_comm (avg _),add_sub_add_right_eq_sub]
  have he : gram ℝ X - w d • A = w d • ((w d)⁻¹ • gram ℝ X - A) := by
    rw [smul_sub,smul_smul,mul_inv_cancel₀ hw.ne',one_smul]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hw]
  exact mul_le_of_le_one_left (norm_nonneg _) hw'

lemma paired_error (p : Pair d) (hsmall : p.r * p.B₀ ≤ 0.0000205) :
    ‖gram ℝ p.X - w d • plus (centered (raw p))‖ ≤ 364 * ‖p.E‖ ∧
    ‖gram ℝ p.Y - w d • minus (centered (raw p))‖ ≤ 364 * ‖p.E‖ := by
  have hx := midpoint_error p hsmall
  have hy := small_centering p hsmall
  constructor
  · refine (side_bound p _ _).trans ?_
    rw [(sides p).1,plus,proj,show midpoint p - raw p -
      (avg _ + (1 - avg _ + H (centered (raw p)) - centered (raw p))) =
      (midpoint p - (1 + H (centered (raw p)))) - (raw p - centered (raw p)) by abel]
    refine (norm_sub_le _ _).trans ?_
    linarith only [hx,hy]
  · refine (side_bound p _ _).trans ?_
    rw [(sides p).2,minus,proj,show midpoint p + raw p -
      (avg _ + (1 - avg _ + H (centered (raw p)) + centered (raw p))) =
      (midpoint p - (1 + H (centered (raw p)))) + (raw p - centered (raw p)) by abel]
    refine (norm_add_le _ _).trans ?_
    linarith only [hx,hy]

end SC.Reciprocal
