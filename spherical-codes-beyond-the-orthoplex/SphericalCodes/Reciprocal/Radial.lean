import SphericalCodes.Reciprocal.Construction

/-! # Scaling a feasible matrix toward the zero matrix -/
noncomputable section
namespace SC.Reciprocal
open Matrix SC.Constructions EndStatement Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : Matrix ι ι ℝ}

lemma quadratic_sub (A : Matrix ι ι ℝ) (ha : A.IsSymm) (i j : ι) :
    let v := Pi.single i (1:ℝ) - Pi.single j 1
    star v ⬝ᵥ (A *ᵥ v) = A i i + A j j - 2*A i j := by
  simp only [star_trivial,sub_dotProduct,single_dotProduct,one_mul,mulVec_sub,
    Pi.sub_apply,mulVec_single_one,Matrix.col_apply,ha.apply i j]
  ring

lemma entry_bound (ha : V.PosSemidef) {a : ℝ} (hd : ∀ i, V i i ≤ a) (i j : ι) :
    |V i j| ≤ a := by
  have hs := isHermitian_iff_isSymm.mp ha.isHermitian
  have h1 := ha.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have h2 := ha.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  rw [quadratic_sub _ hs] at h2
  simp only [star_trivial,add_dotProduct,single_dotProduct,one_mul,mulVec_add,
    Pi.add_apply,mulVec_single_one,Matrix.col_apply,hs.apply i j] at h1
  rw [abs_le]
  constructor <;> linarith [hd i,hd j]

lemma φ_scale (x z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    z^2 * φ x ≤ φ (z*x) ∧ φ (z*x) ≤ z * φ x := by
  have h0 := φ_nn x
  have h1 := φ_nn (z*x)
  have h2 := φ_square (z*x)
  have h3 := congrArg (fun u => z^2 * u) (φ_square x)
  have hle : φ (z*x) ≤ z * φ x := by
    have h4 := mul_nonneg (mul_nonneg hz (sub_nonneg.mpr hz')) h0
    by_contra! h
    have h5 := pow_le_pow_left₀ (mul_nonneg hz h0) h.le 2
    linarith only [h,h2,h3,h4,h5]
  refine ⟨?_,hle⟩
  linarith only [h2,h3,pow_le_pow_left₀ h1 hle 2]

lemma radial (hv : V.IsSymm) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (z • H V - H (z • V)).PosSemidef ∧
    (H (z • V) - z^2 • H V).PosSemidef := by
  let h := isHermitian_iff_isSymm.mpr hv
  have he : z • V = spectral h (fun i => z * h.eigenvalues i) := by
    rw [← spec_smul,spec_self]
  rw [he,H_of_spec,H_spec h,spec_smul,spec_smul,spec_sub,spec_sub]
  exact ⟨spec_psd _ (fun _ => sub_nonneg.mpr (φ_scale _ _ hz hz').2),
    spec_psd _ (fun _ => sub_nonneg.mpr (φ_scale _ _ hz hz').1)⟩

lemma radial_cap {a z : ℝ} (p : Admissible V a) (hz : 0 ≤ z) (hz' : z ≤ 1) (i j : ι) :
    H (z • V) i j + |(z • V) i j| ≤ 2/(Fintype.card ι:ℝ) * z * (2-z) := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨h1,h2⟩ := radial p.symm hz hz'
  have he (k : ι) : (z • H V - H (z • V)) k k ≤
      z * (1-z) * (2/(Fintype.card ι:ℝ)) := by
    have h3 := h2.diag_nonneg (i := k)
    simp only [Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,p.hdiag] at h3 ⊢
    linarith only [h3,mul_le_mul_of_nonneg_left p.bound (mul_nonneg hz (sub_nonneg.mpr hz'))]
  have h3 := (abs_le.mp (entry_bound h1 he i j)).1
  have h4 := p.cap_all i j
  rw [S_apply] at h4
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at h3 ⊢
  rw [abs_mul,abs_of_nonneg hz]
  linarith only [h3,mul_le_mul_of_nonneg_left h4 hz]

lemma admissible_scale {a b z : ℝ} (p : Admissible V a) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hd : ∀ i, H (z • V) i i = b) : Admissible (z • V) b := by
  refine ⟨p.symm.smul _,?_,?_,hd,?_⟩
  · intro i; simp [Matrix.smul_apply,p.diag]
  · intro i; simp [Matrix.smul_apply,← mul_sum,p.row]
  · intro i j _
    linarith only [radial_cap p hz hz' i j,mul_nonneg
      (show 0 ≤ 2/(Fintype.card ι:ℝ) by positivity) (sq_nonneg (1-z))]

end SC.Reciprocal
