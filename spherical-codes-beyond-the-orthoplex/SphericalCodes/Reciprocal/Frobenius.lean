import SphericalCodes.Reciprocal.Radial

/-!
# Comparing two spectral functions

In the eigenbases of the two inputs, each entry of a difference is a
scalar difference times the overlap between two basis vectors. We use
this for strict contraction and for taking square roots in the Gram
stability estimate.
-/
noncomputable section
namespace SC.Reciprocal
open Matrix SC.Spectral Finset
open scoped Matrix.Norms.Frobenius
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X Y : Matrix ι ι ℝ}

lemma frob_sq (A : Matrix ι ι ℝ) : ‖A‖^2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs]

lemma frob_trace (A : Matrix ι ι ℝ) : ‖A‖^2 = (A * Aᵀ).trace := by
  rw [frob_sq]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,transpose_apply,sq]

lemma mixed_norm (hx : X.IsHermitian) (hy : Y.IsHermitian) (A : Matrix ι ι ℝ) :
    ‖(basisMat hx)ᵀ * A * basisMat hy‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [frob_trace,frob_trace,transpose_mul,transpose_mul,transpose_transpose,
    ← Matrix.mul_assoc,Matrix.mul_assoc (_ * _) _ ((basisMat hy)ᵀ),basis_right,mul_one,
    ← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,basis_right,one_mul]

lemma mixed_entry (hx : X.IsHermitian) (hy : Y.IsHermitian) (a b : ι → ℝ) (i j : ι) :
    ((basisMat hx)ᵀ * (spectral hx a - spectral hy b) * basisMat hy) i j =
      (a i - b j) * ((basisMat hx)ᵀ * basisMat hy) i j := by
  have he : (basisMat hx)ᵀ * spectral hx a = diagonal a * (basisMat hx)ᵀ := by
    rw [spectral,← Matrix.mul_assoc,← Matrix.mul_assoc,basis_left,one_mul]
  have hf : spectral hy b * basisMat hy = basisMat hy * diagonal b := by
    rw [spectral,Matrix.mul_assoc (_ * _),basis_left,mul_one]
  rw [mul_sub,sub_mul,he,Matrix.mul_assoc,Matrix.mul_assoc, hf,← Matrix.mul_assoc _ _ (diagonal b),
    Matrix.sub_apply,diagonal_mul,mul_diagonal]
  ring

lemma mixed (hx : X.IsHermitian) (hy : Y.IsHermitian) (a b : ι → ℝ) :
    ‖spectral hx a - spectral hy b‖ ^ 2 =
      ∑ i, ∑ j, ((a i - b j) * ((basisMat hx)ᵀ * basisMat hy) i j)^2 := by
  rw [← mixed_norm hx hy, frob_sq]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mixed_entry]

lemma φ_strict {x y : ℝ} (h : x ≠ y) : |φ x - φ y| < |x-y| := by
  have he : (φ x - φ y) * ((1 + φ x) + (1 + φ y)) = (x-y) * (x+y) := by
    linarith only [φ_square x,φ_square y]
  have hp : 0 < (1 + φ x) + (1 + φ y) := by linarith [φ_nn x,φ_nn y]
  apply lt_of_mul_lt_mul_right _ hp.le
  conv_lhs => rhs; rw [← abs_of_pos hp]
  rw [← abs_mul,he,abs_mul]
  exact mul_lt_mul_of_pos_left
    ((abs_add_le _ _).trans_lt (add_lt_add (φ_abs _) (φ_abs _)))
    (abs_pos.mpr (sub_ne_zero.mpr h))

private lemma strict_term (x y c : ℝ) (h : (x-y) * c ≠ 0) :
    ((φ x - φ y) * c)^2 < ((x-y) * c)^2 := by
  have hx := sub_ne_zero.mp (left_ne_zero_of_mul h)
  have hc := abs_pos.mpr (right_ne_zero_of_mul h)
  rw [← sq_abs,← sq_abs ((x-y) * c),abs_mul,abs_mul]
  exact pow_lt_pow_left₀ (mul_lt_mul_of_pos_right (φ_strict hx) hc)
    (mul_nonneg (abs_nonneg _) hc.le) (by norm_num)

lemma H_strict (hx : X.IsSymm) (hy : Y.IsSymm) (hne : X ≠ Y) :
    ‖H X - H Y‖ < ‖X - Y‖ := by
  let h := isHermitian_iff_isSymm.mpr hx
  let g := isHermitian_iff_isSymm.mpr hy
  have ht := mixed h g h.eigenvalues g.eigenvalues
  rw [spec_self,spec_self] at ht
  have hn : 0 < ‖X-Y‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  rw [ht] at hn
  obtain ⟨i,hi,ht'⟩ := (sum_pos_iff_of_nonneg (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)).mp hn
  obtain ⟨j,hj,hij⟩ := (sum_pos_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp ht'
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [H_spec h,H_spec g,mixed,ht]
  have ha (x y c : ℝ) : ((φ x - φ y)*c)^2 ≤ ((x-y)*c)^2 := by
    by_cases hz : (x-y)*c = 0
    · rcases mul_eq_zero.mp hz with hz | hz
      · simp [sub_eq_zero.mp hz]
      · simp [hz]
    exact (strict_term _ _ _ hz).le
  refine sum_lt_sum (fun _ _ => sum_le_sum fun _ _ => ha _ _ _) ⟨i,hi,?_⟩
  exact sum_lt_sum (fun _ _ => ha _ _ _)
    ⟨j,hj,strict_term _ _ _ (fun h0 => by rw [h0] at hij; norm_num at hij)⟩

lemma H_lipschitz (hx : X.IsSymm) (hy : Y.IsSymm) : ‖H X - H Y‖ ≤ ‖X-Y‖ := by
  by_cases h : X = Y
  · simp [h]
  exact (H_strict hx hy h).le

lemma sqrt_bound (hx : X.PosSemidef) (hy : Y.IsSymm) :
    ‖X - (1 + H Y)‖ ≤ ‖X*X - (1 + Y*Y)‖ := by
  let h := hx.isHermitian
  let g := isHermitian_iff_isSymm.mpr hy
  let b := fun j => 1 + φ (g.eigenvalues j)
  have hb : spectral g b = 1 + H Y := by rw [H_spec g,← spec_one g,spec_add]
  have ht := mixed h g h.eigenvalues b
  rw [spec_self,hb] at ht
  have hu := mixed h g (fun i => h.eigenvalues i * h.eigenvalues i) (fun j => b j * b j)
  rw [← spec_mul,← spec_mul,spec_self,hb] at hu
  have he : (1+H Y)*(1+H Y) = 1 + Y*Y := by rw [← H_square hy]; noncomm_ring
  rw [he] at hu
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [ht,hu]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have ha : 1 ≤ h.eigenvalues i + b j :=
    by unfold b; linarith [show 0 ≤ h.eigenvalues i from hx.eigenvalues_nonneg i,φ_nn (g.eigenvalues j)]
  rw [show h.eigenvalues i * h.eigenvalues i - b j * b j =
    (h.eigenvalues i - b j) * (h.eigenvalues i + b j) by ring,
    mul_right_comm]
  conv_rhs => rw [mul_pow]
  exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ ha)

end SC.Reciprocal
