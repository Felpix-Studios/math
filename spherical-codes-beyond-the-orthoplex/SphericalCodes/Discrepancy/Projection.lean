import SphericalCodes.Discrepancy.Paley
import SphericalCodes.Strong.Envelope

/-! # The centered projection in the Paley blocks -/

noncomputable section
open scoped Matrix
open SC.Kernel SC.Constructions
namespace SC.Discrepancy

variable {m : ℕ}

lemma proj_idem (m : ℕ) : proj (Fin m) * proj (Fin m) = proj (Fin m) := by
  rw [proj,sub_mul,one_mul,mul_sub,mul_one,mul_avg_of_row avg_row]
  abel

lemma proj_psd (m : ℕ) : (proj (Fin m)).PosSemidef := by
  have ht := Matrix.posSemidef_conjTranspose_mul_self (proj (Fin m))
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial,proj_symm.eq,proj_idem] at ht

lemma proj_trace (hm : 0 < m) : (proj (Fin m)).trace = (m:ℝ)-1 := by
  have hp : (m:ℝ) ≠ 0 := by positivity
  rw [proj,Matrix.trace_sub,Matrix.trace_one,Fintype.card_fin]
  simp [Matrix.trace,hp]

lemma proj_norm (hm : 1 < m) : ‖lift (proj (Fin m))‖ = 1 := by
  let B := lift (proj (Fin m))
  have he : star B * B = B := by
    rw [show B = _ from rfl,← lift_transpose,proj_symm.eq,← lift_mul,proj_idem]
  have hn : B ≠ 0 := by
    intro hz
    have h := congrArg (compress m) hz
    rw [show B = lift (proj (Fin m)) from rfl,compress_lift] at h
    have hz' : compress m 0 = 0 := by ext; simp [compress]
    have h₁ := proj_trace (show 0 < m by omega)
    rw [h,hz',Matrix.trace_zero] at h₁
    linarith [show (1:ℝ) < m by exact_mod_cast hm]
  have hh := CStarRing.norm_star_mul_self (x := B)
  rw [he] at hh
  exact mul_left_cancel₀ (norm_ne_zero_iff.mpr hn) (by rw [mul_one]; exact hh.symm)

lemma lift_avg (hm : 0 < m) : lift (avg (Fin m)) = J := by
  unfold avg
  rw [Fintype.card_fin,SC.Limit.lift_const hm,mul_inv_cancel₀ (by positivity),one_smul]

lemma weight_eq (m : ℕ) : weight m = 1 - cost m := by
  rw [weight,cost]
  field_simp
  ring

lemma factor_nonneg (hm : 1 < m) : 0 ≤ factor m := by
  have hp : (1:ℝ) < m := by exact_mod_cast hm
  exact div_nonneg (by unfold weight; positivity) (sub_nonneg.mpr hp.le)

lemma difference_eq (hm : 0 < m) :
    lift (difference m) - J = (cost m - factor m) • lift (proj (Fin m)) := by
  rw [difference,center,lift_sub,lift_add,lift_smul,lift_smul,lift_smul,proj,
    lift_sub,lift_avg hm,weight_eq,sub_smul,sub_smul,one_smul,smul_sub,smul_sub]
  abel

lemma center_trace (hm : 1 < m) : tr (lift (center m)) = weight m := by
  have h₁ : (1:ℝ) < m := by exact_mod_cast hm
  rw [center,(tr_lift ((proj_psd _).smul (factor_nonneg hm))).2,Matrix.trace_smul,
    proj_trace (by omega),smul_eq_mul,factor,div_mul_cancel₀ _ (sub_pos.mpr h₁).ne']

lemma Character.cross_product {E : Mat m} (he : Character E) (hm : 1 < m) :
    cross E * (cross E)ᵀ = (factor m ^ 2 * m) • proj (Fin m) := by
  have h : (m:ℝ) • (1 : Mat m) - ones (Fin m) = (m:ℝ) • proj (Fin m) := by
    rw [proj,smul_sub]
    congr 1
    ext i j
    simp [Nat.ne_of_gt (show 0 < m by omega)]
  rw [cross, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, he.gram,h,
    smul_smul,smul_smul,neg_mul_neg,← sq]

lemma Character.cross_norm {E : Mat m} (he : Character E) (hm : 1 < m) :
    ‖lift (cross E)‖ ^ 2 = factor m ^ 2 * m := by
  have hx := CStarRing.norm_star_mul_self (x := star (lift (cross E)))
  rw [star_star,op_norm_star,← sq,← lift_transpose,← lift_mul,he.cross_product hm,
    lift_smul,norm_smul,proj_norm hm,mul_one,Real.norm_of_nonneg (by positivity)] at hx
  exact hx.symm

lemma Character.cross_hs {E : Mat m} (he : Character E) (hm : 1 < m) :
    hsSq (lift (cross E)) = factor m ^ 2 * m * ((m:ℝ)-1) := by
  rw [hsSq,← lift_transpose,← lift_mul,he.cross_product hm,
    (tr_lift ((proj_psd _).smul (by positivity : 0 ≤ factor m ^ 2 * m))).2,
    Matrix.trace_smul,proj_trace (by omega),smul_eq_mul]

end SC.Discrepancy
