import SphericalCodes.Reciprocal.Construction

/-! # Schur equality in paired coordinates -/
noncomputable section
namespace SC.Reciprocal
open Matrix SC.Constructions
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : Matrix ι ι ℝ}

def InverseOnCentered (T R : Matrix ι ι ℝ) : Prop :=
  R.IsSymm ∧ T * avg ι = 0 ∧ R * avg ι = 0 ∧ T * R = proj ι ∧ R * T = proj ι

lemma kernel_iff {T R : Matrix ι ι ℝ} (h : InverseOnCentered T R) (x : ι → ℝ) :
    T *ᵥ x = 0 ↔ ∃ c : ℝ, ∀ i, x i = c := by
  constructor
  · intro hx
    have ht : proj ι *ᵥ x = 0 := by rw [← h.2.2.2.2,← mulVec_mulVec,hx,mulVec_zero]
    rw [proj,sub_mulVec,one_mulVec,sub_eq_zero] at ht
    exact ⟨∑ j, (Fintype.card ι:ℝ)⁻¹ * x j,fun i => congrFun ht i⟩
  · rintro ⟨c,hc⟩
    have hx : avg ι *ᵥ x = x := by
      ext i
      simp only [mulVec,dotProduct,hc,← Finset.sum_mul,avg_row,one_mul]
    rw [← hx,mulVec_mulVec,h.2.1,zero_mulVec]

lemma schur (hv : V.IsSymm) (hr : ∀ i, ∑ j, V i j = 0) {t : ℝ} (ht : t ≠ 0) :
    let K := t • ((1/2:ℝ) • H V)
    let A := t • ((-1/2:ℝ) • V)
    let T := t • (proj ι + (1/2:ℝ) • H V)
    ∃ R, InverseOnCentered T R ∧ K = A * R * Aᵀ := by
  let B := 1 + (1/2:ℝ) • H V
  have hb : B.IsSymm := isSymm_one.add ((H_symm hv).smul _)
  have hu : IsUnit B :=
    (PosDef.one.add_posSemidef ((H_psd hv).smul (by norm_num : (0:ℝ) ≤ 1/2))).isUnit
  have hi : B⁻¹ * B = 1 := nonsing_inv_mul B ((isUnit_iff_isUnit_det B).mp hu)
  have hj : B * avg ι = avg ι := by
    rw [show B = 1 + (1/2:ℝ) • H V from rfl,add_mul,one_mul,Matrix.smul_mul,
      mul_avg_of_centered (H_center hv hr),smul_zero,add_zero]
  have hk : B⁻¹ * avg ι = avg ι := by
    conv_lhs => rhs; rw [← hj]
    rw [← Matrix.mul_assoc,hi,one_mul]
  have hl : avg ι * B = avg ι := by
    simpa only [transpose_mul,hb.eq,avg_symm.eq] using congrArg transpose hj
  let R := B⁻¹ - avg ι
  have hs : R.IsSymm := hb.inv.sub avg_symm
  have hh : R * avg ι = 0 := by rw [show R = B⁻¹ - avg ι from rfl,sub_mul,hk,
    mul_avg_of_row avg_row,sub_self]
  have hR : R * B = proj ι := by rw [show R = B⁻¹ - avg ι from rfl,sub_mul,hi,hl,proj]
  have hT : proj ι + (1/2:ℝ) • H V = B - avg ι := by unfold B proj; abel
  have hrt : R * (B - avg ι) = proj ι := by rw [mul_sub,hR,hh,sub_zero]
  have htr : (B - avg ι) * R = proj ι := by
    simpa only [transpose_mul,hs.eq,(hb.sub avg_symm).eq,proj_symm.eq] using
      congrArg transpose hrt
  have hcomm : V * B = B * V := by
    unfold B
    rw [mul_add,add_mul,mul_one,one_mul,Matrix.mul_smul,Matrix.smul_mul,H_comm hv]
  have hquad : (1/2:ℝ) • H V = (1/4:ℝ) • (V * R * V) := by
    apply hu.mul_right_cancel
    rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_assoc (V * R),hcomm,
      ← Matrix.mul_assoc,Matrix.mul_assoc V R,hR,mul_proj_of_centered hr,
      show B = 1 + (1/2:ℝ) • H V from rfl,mul_add,mul_one,Matrix.mul_smul,← H_square hv]
    ext i j
    simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
    ring
  dsimp only
  rw [hT]
  refine ⟨t⁻¹ • R,⟨hs.smul _,?_,?_,?_,?_⟩,?_⟩
  · rw [Matrix.smul_mul,sub_mul,hj,mul_avg_of_row avg_row,sub_self,smul_zero]
  · rw [Matrix.smul_mul,hh,smul_zero]
  · rw [Matrix.smul_mul,Matrix.mul_smul,htr,smul_smul,mul_inv_cancel₀ ht,one_smul]
  · rw [Matrix.smul_mul,Matrix.mul_smul,hrt,smul_smul,inv_mul_cancel₀ ht,one_smul]
  · rw [hquad]
    simp only [transpose_smul,hv.eq,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
    congr 1
    field_simp
    ring

end SC.Reciprocal
