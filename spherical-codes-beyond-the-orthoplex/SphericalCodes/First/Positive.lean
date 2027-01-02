import SphericalCodes.First.Orient

/-! # Positive real Hilbert-space operators -/
noncomputable section
namespace SC.First
open SC.Kernel ContinuousLinearMap
open scoped RealInnerProductSpace
variable {A B X Y : Op} {a : ℝ}

lemma pos_iff : A.IsPositive ↔ star A = A ∧ ∀ x, 0 ≤ ⟪A x,x⟫ := by
  rw [isPositive_iff,← isSelfAdjoint_iff_isSymmetric]
  rfl

lemma pos_scale (h : A.IsPositive) (ha : 0 ≤ a) : (a • A).IsPositive := by
  refine pos_iff.mpr ⟨by rw [star_smul,star_trivial,h.isSelfAdjoint.star_eq],fun x => ?_⟩
  rw [smul_apply,real_inner_smul_left]
  exact mul_nonneg ha (h.inner_nonneg_left x)

lemma pos_square (h : star A = A) : (A*A).IsPositive := by
  have hp : (A * star A).IsPositive := isPositive_self_comp_adjoint A
  rwa [h] at hp

lemma inner_norm (A : Op) (x : H) : |⟪A x,x⟫| ≤ ‖A‖ * ‖x‖^2 := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (A.le_opNorm x) (norm_nonneg _)

lemma shifted_pos (h : star A = A) (ha : ‖A‖ ≤ a) : (a • (1:Op) - A).IsPositive := by
  refine pos_iff.mpr ⟨by rw [star_sub,h,star_smul,star_trivial,star_one],fun x => ?_⟩
  rw [sub_apply,smul_apply,one_apply_eq_self,inner_sub_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  linarith only [(abs_le.mp (inner_norm A x)).2,mul_le_mul_of_nonneg_right ha (sq_nonneg ‖x‖)]

lemma shifted_norm (h : A.IsPositive) (ha : ‖A‖ ≤ a) : ‖a • (1:Op) - A‖ ≤ a := by
  have ht := shifted_pos h.isSelfAdjoint.star_eq ha
  rw [norm_eq_iSup_rayleighQuotient _ ht.isSymmetric]
  refine ciSup_le fun x => ?_
  by_cases hx : x = 0
  · simpa [hx] using (norm_nonneg A).trans ha
  rw [rayleighQuotient,reApplyInnerSelf_apply,RCLike.re_to_real,abs_div,
    abs_of_nonneg (ht.inner_nonneg_left x),abs_of_nonneg (sq_nonneg _),
    div_le_iff₀ (by positivity),sub_apply,smul_apply,one_apply_eq_self,inner_sub_left,
    real_inner_smul_left,real_inner_self_eq_norm_sq]
  exact sub_le_self _ (h.inner_nonneg_left x)

lemma add_unit (h : A.IsPositive) : IsUnit (1+A) := by
  refine isUnit_of_forall_le_norm_inner_map _ (c := 1) (by norm_num) ?_
  intro x
  rw [Real.norm_eq_abs,add_apply,one_apply_eq_self,inner_add_left,real_inner_self_eq_norm_sq]
  simp only [NNReal.coe_one,mul_one]
  exact (le_add_of_nonneg_right (h.inner_nonneg_left x)).trans (le_abs_self _)

lemma rayleigh_sylvester (hx : X.IsPositive) (hy : Y.IsPositive)
    (he : X * B + B * Y + (B + B) = 0) : B = 0 := by
  let a := ‖X‖ + ‖Y‖
  have ha : 0 ≤ a := by unfold a; positivity
  have hl := shifted_norm hx (show ‖X‖ ≤ a from le_add_of_nonneg_right (norm_nonneg _))
  have hr := shifted_norm hy (show ‖Y‖ ≤ a from le_add_of_nonneg_left (norm_nonneg _))
  have h : (a • (1:Op) - X) * B + B * (a • (1:Op) - Y) = (a + a + 2) • B := by
    rw [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
      add_smul (a+a) 2 B,add_smul a a B,two_smul]
    rw [show a • B - X * B + (a • B - B * Y) = (a • B + a • B) - (X * B + B * Y) by abel,
      show X * B + B * Y = -(B + B) from eq_neg_of_add_eq_zero_left he,sub_neg_eq_add]
  have hh := norm_add_le ((a • (1:Op) - X) * B) (B * (a • (1:Op) - Y))
  rw [h,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < a+a+2)] at hh
  apply norm_eq_zero.mp
  linarith only [hh,norm_nonneg B,norm_mul_le (a • (1:Op) - X) B,norm_mul_le B (a • (1:Op) - Y),
    mul_le_mul_of_nonneg_right hl (norm_nonneg B),mul_le_mul_of_nonneg_left hr (norm_nonneg B)]

end SC.First
