import SphericalCodes.Spectral.Spectrum
import SphericalCodes.Constructions.Support

/-!
# The positive square root for reciprocal blocks

We use the positive square root in Mathlib and compute in an orthonormal
eigenbasis of the input matrix. Throughout, avg is J/m and proj is I−J/m.
-/
noncomputable section
namespace SC.Reciprocal
open Matrix SC.Spectral SC.Constructions
open scoped MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : Matrix ι ι ℝ}

def H (V : Matrix ι ι ℝ) := CFC.sqrt (1 + V^2) - 1

def φ (x : ℝ) := √(1 + x^2) - 1

lemma φ_nn (x : ℝ) : 0 ≤ φ x := by
  unfold φ
  have h := Real.sq_sqrt (show 0 ≤ 1 + x^2 by positivity)
  nlinarith [Real.sqrt_nonneg (1+x^2)]

lemma φ_square (x : ℝ) : φ x * φ x + φ x + φ x = x*x := by
  unfold φ
  linarith only [Real.sq_sqrt (show 0 ≤ 1 + x^2 by positivity)]

lemma φ_abs (x : ℝ) : |x| < 1 + φ x := by
  have h := φ_square x
  nlinarith [φ_nn x,sq_abs x,abs_nonneg x]

def spectral (h : V.IsHermitian) (a : ι → ℝ) : Matrix ι ι ℝ :=
  basisMat h * diagonal a * (basisMat h)ᵀ

variable (h : V.IsHermitian)

lemma spec_self : spectral h h.eigenvalues = V := (diag_basis h).symm

lemma spec_one : spectral h (fun _ => 1) = 1 := by
  rw [spectral,diagonal_one,mul_one,basis_right]

lemma spec_add (a b : ι → ℝ) :
    spectral h a + spectral h b = spectral h (fun i => a i + b i) := by
  rw [spectral,spectral,← add_mul,← mul_add,diagonal_add]; rfl

lemma spec_sub (a b : ι → ℝ) :
    spectral h a - spectral h b = spectral h (fun i => a i - b i) := by
  rw [spectral,spectral,← sub_mul,← mul_sub,diagonal_sub]; rfl

lemma spec_smul (t : ℝ) (a : ι → ℝ) :
    t • spectral h a = spectral h (fun i => t * a i) := by
  rw [spectral,← Matrix.smul_mul,← Matrix.mul_smul,← diagonal_smul]; rfl

lemma spec_mul (a b : ι → ℝ) :
    spectral h a * spectral h b = spectral h (fun i => a i * b i) := by
  simp only [spectral]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (_ * _) _ (basisMat h),
    basis_left,mul_one,Matrix.mul_assoc (basisMat h) (diagonal a),diagonal_mul_diagonal]

lemma spec_psd {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) : (spectral h a).PosSemidef :=
  (PosSemidef.diagonal ha).mul_mul_conjTranspose_same (basisMat h)

lemma spec_pd {a : ι → ℝ} (ha : ∀ i, 0 < a i) : (spectral h a).PosDef := by
  have hi : IsUnit (basisMat h) := ⟨⟨_,_,basis_right h,basis_left h⟩,rfl⟩
  exact (PosDef.diagonal ha).mul_mul_conjTranspose_same (vecMul_injective_iff_isUnit.mpr hi)

lemma H_unique (W : Matrix ι ι ℝ) (hw : (1+W).PosSemidef)
    (hsq : W*W + W + W = V*V) : H V = W := by
  have he : (1+W)*(1+W) = 1 + V^2 := by rw [sq,← hsq]; noncomm_ring
  rw [H,CFC.sqrt_unique he hw.nonneg]
  abel

lemma H_of_spec (a : ι → ℝ) :
    H (spectral h a) = spectral h (fun i => φ (a i)) := by
  apply H_unique
  · exact PosSemidef.one.add (spec_psd h (fun _ => φ_nn _))
  · rw [spec_mul,spec_add,spec_add,spec_mul]
    exact congrArg (spectral h) (funext fun _ => φ_square _)

lemma H_spec : H V = spectral h (fun i => φ (h.eigenvalues i)) := by
  simpa only [spec_self] using H_of_spec h h.eigenvalues

lemma H_psd (hv : V.IsSymm) : (H V).PosSemidef := by
  rw [H_spec (isHermitian_iff_isSymm.mpr hv)]
  exact spec_psd _ (fun _ => φ_nn _)

lemma H_symm (hv : V.IsSymm) : (H V).IsSymm :=
  isHermitian_iff_isSymm.mp (H_psd hv).isHermitian

lemma H_square (hv : V.IsSymm) : H V * H V + H V + H V = V * V := by
  let h := isHermitian_iff_isSymm.mpr hv
  rw [H_spec h,spec_mul,spec_add,spec_add]
  conv_rhs => rw [← spec_self h,spec_mul]
  exact congrArg (spectral h) (funext fun _ => φ_square _)

lemma H_comm (hv : V.IsSymm) : H V * V = V * H V := by
  let h := isHermitian_iff_isSymm.mpr hv
  rw [H_spec h]
  conv_lhs => rhs; rw [← spec_self h]
  conv_rhs => lhs; rw [← spec_self h]
  rw [spec_mul,spec_mul]
  exact congrArg (spectral h) (funext fun _ => mul_comm _ _)

lemma H_pos (hv : V.IsSymm) : (1 + H V - V).PosDef := by
  let h := isHermitian_iff_isSymm.mpr hv
  rw [H_spec h]
  conv => arg 1; rhs; rw [← spec_self h]
  rw [← spec_one h,spec_add,spec_sub]
  exact spec_pd _ (fun i => sub_pos.mpr ((le_abs_self _).trans_lt (φ_abs _)))

lemma H_center (hv : V.IsSymm) (hr : ∀ i, ∑ j, V i j = 0) :
    ∀ i, ∑ j, H V i j = 0 := by
  have h0 : V *ᵥ 1 = 0 := by ext i; simp [mulVec,dotProduct,hr]
  have hu : IsUnit (1 + (1 + H V)) :=
    (PosDef.one.add_posSemidef (PosSemidef.one.add (H_psd hv))).isUnit
  have h1 : H V *ᵥ 1 = 0 := by
    apply mulVec_injective_iff_isUnit.mpr hu
    rw [mulVec_zero, mulVec_mulVec, add_mul,one_mul,add_mul,one_mul,
      show H V + (H V + H V * H V) = V * V by rw [← H_square hv]; abel,
      ← mulVec_mulVec,h0,mulVec_zero]
  intro i
  simpa [mulVec,dotProduct] using congrFun h1 i

end SC.Reciprocal
