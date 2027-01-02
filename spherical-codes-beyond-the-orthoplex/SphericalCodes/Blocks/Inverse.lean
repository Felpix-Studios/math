import SphericalCodes.Spectral.Spectrum

/-!
# Kernel projector and pseudoinverse

Conjugating a real diagonal matrix by the eigenbasis gives the
projector onto the zero eigenspace and the inverse on its orthogonal
complement. Real inversion sends zero to zero.
-/

noncomputable section
namespace SC.Blocks
open Matrix Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℝ}

private def inBasis (hT : T.IsHermitian) (f : ι → ℝ) :=
  basisMat hT * diagonal f * (basisMat hT)ᵀ

private lemma inBasis_mul (hT : T.IsHermitian) (f g : ι → ℝ) :
    inBasis hT f * inBasis hT g = inBasis hT (fun i => f i * g i) := by
  unfold inBasis
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (basisMat hT)ᵀ,
    basis_left, Matrix.mul_one, Matrix.mul_assoc (basisMat hT), diagonal_mul_diagonal]

private lemma inBasis_symm (hT : T.IsHermitian) (f : ι → ℝ) :
    (inBasis hT f)ᵀ = inBasis hT f := by
  simp [inBasis, transpose_mul, Matrix.mul_assoc]

/-- The inverse on nonzero eigenvectors, zero on the kernel. -/
def pinv (hT : T.IsHermitian) := inBasis hT fun i => (hT.eigenvalues i)⁻¹

/-- The orthogonal projection on the kernel. -/
def nullProj (hT : T.IsHermitian) := 1 - pinv hT * T

lemma pinv_symm (hT : T.IsHermitian) : (pinv hT)ᵀ = pinv hT := inBasis_symm hT _

lemma pinv_psd (hT : T.PosSemidef) : (pinv hT.isHermitian).PosSemidef := by
  have h : (diagonal (fun i => (hT.isHermitian.eigenvalues i)⁻¹)).PosSemidef :=
    PosSemidef.diagonal fun i => inv_nonneg.mpr (hT.eigenvalues_nonneg i)
  exact h.mul_mul_conjTranspose_same (basisMat _)

lemma pinv_mul (hT : T.IsHermitian) : pinv hT * T = 1 - nullProj hT := by
  rw [nullProj,sub_sub_cancel]

lemma mul_pinv (hT : T.IsHermitian) : T * pinv hT = 1 - nullProj hT := by
  rw [← pinv_mul]
  have he : inBasis hT hT.eigenvalues = T := (diag_basis hT).symm
  change T * inBasis hT _ = inBasis hT _ * T
  conv_lhs => arg 1; rw [← he]
  conv_rhs => arg 2; rw [← he]
  simp only [inBasis_mul, mul_comm]

lemma nullProj_symm (hT : T.IsHermitian) : (nullProj hT)ᵀ = nullProj hT := by
  conv_lhs => unfold nullProj
  rw [transpose_sub, transpose_one, transpose_mul, pinv_symm,
    (isHermitian_iff_isSymm.mp hT).eq, mul_pinv, sub_sub_cancel]

private lemma pinv_sandwich (hT : T.IsHermitian) : T * pinv hT * T = T := by
  have he : inBasis hT hT.eigenvalues = T := (diag_basis hT).symm
  conv_lhs =>
    arg 1
    arg 1
    rw [← he]
  conv_lhs => arg 2; rw [← he]
  unfold pinv
  rw [inBasis_mul,inBasis_mul]
  refine Eq.trans (congrArg (inBasis hT) ?_) he
  funext i
  by_cases h : hT.eigenvalues i = 0 <;> simp [h]

lemma mul_nullProj (hT : T.IsHermitian) : T * nullProj hT = 0 := by
  rw [nullProj, mul_sub,Matrix.mul_one,← Matrix.mul_assoc,pinv_sandwich,sub_self]

lemma nullProj_mul (hT : T.IsHermitian) : nullProj hT * T = 0 := by
  simpa only [transpose_mul, nullProj_symm, (isHermitian_iff_isSymm.mp hT).eq,
    transpose_zero] using congrArg transpose (mul_nullProj hT)

lemma nullProj_idem (hT : T.IsHermitian) : nullProj hT * nullProj hT = nullProj hT := by
  conv_lhs => arg 1; unfold nullProj
  rw [sub_mul, Matrix.one_mul, Matrix.mul_assoc, mul_nullProj, Matrix.mul_zero, sub_zero]

lemma pinv_nullProj (hT : T.IsHermitian) : pinv hT * nullProj hT = 0 := by
  have he : inBasis hT hT.eigenvalues = T := (diag_basis hT).symm
  have h1 : pinv hT * T * pinv hT = pinv hT := by
    conv_lhs => arg 1; arg 2; rw [← he]
    unfold pinv
    rw [inBasis_mul,inBasis_mul]
    apply congrArg (inBasis hT)
    ext i
    by_cases h : hT.eigenvalues i = 0 <;> simp [h]
  rw [show nullProj hT = 1-T*pinv hT by rw [mul_pinv,sub_sub_cancel],
    mul_sub, Matrix.mul_one,← Matrix.mul_assoc,h1,sub_self]

lemma nullProj_pinv (hT : T.IsHermitian) : nullProj hT * pinv hT = 0 := by
  simpa only [transpose_mul, nullProj_symm, pinv_symm,
    transpose_zero] using congrArg transpose (pinv_nullProj hT)

/-- Range of the projector is exactly the kernel, including in the singular case. -/
lemma range_nullProj (hT : T.IsHermitian) :
    LinearMap.range (nullProj hT).mulVecLin = LinearMap.ker T.mulVecLin := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    change T *ᵥ (nullProj hT *ᵥ y) = 0
    rw [mulVec_mulVec,mul_nullProj,zero_mulVec]
  intro hx
  change T *ᵥ x = 0 at hx
  refine ⟨x,?_⟩
  change nullProj hT *ᵥ x = x
  rw [nullProj,sub_mulVec,one_mulVec,← mulVec_mulVec,hx,mulVec_zero,sub_zero]

lemma rank_nullProj (hT : T.IsHermitian) :
    T.rank + (nullProj hT).rank = Fintype.card ι := by
  unfold Matrix.rank
  rw [range_nullProj, LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi]

end SC.Blocks
