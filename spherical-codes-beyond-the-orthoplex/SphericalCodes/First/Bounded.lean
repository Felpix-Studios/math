import SphericalCodes.First.Reciprocal

/-! # Bounding positive kernels by diagonal tests -/
noncomputable section
namespace SC.First
open SC.Kernel ContinuousLinearMap
open scoped RealInnerProductSpace
variable {B V : Op} {c : ℝ}

lemma positive_mass {f : H} (hf : 0 ≤ f) (hne : f ≠ 0) : 0 < ⟪f,one⟫ := by
  refine (inner_nn hf one_nonneg).lt_of_ne ?_
  intro h
  have h0 : -f = 0 := by
    refine test_zero ?_ ?_
    · intro g hg
      rw [inner_neg_right]
      exact neg_nonpos.mpr (inner_nn hg hf)
    · rw [inner_neg_right,real_inner_comm,← h,neg_zero]
  exact hne (neg_eq_zero.mp h0)

lemma sym_inner (h : star B = B) (f g : H) : ⟪B f,g⟫ = ⟪f,B g⟫ := by
  have h' : B.adjoint = B := h
  simpa only [h'] using adjoint_inner_left B g f

lemma bound_of_diag (hp : B.IsPositive) (h : ∀ f : H, 0 ≤ f → ⟪f,B f⟫ ≤ c * ⟪f,one⟫^2) :
    Bound B c := by
  refine bound_iff.mpr ?_
  intro f g hf hg
  by_cases hf0 : f = 0
  · simp [hf0]
  by_cases hg0 : g = 0
  · simp [hg0]
  have hf' := positive_mass hf hf0
  have hg' := positive_mass hg hg0
  have hh : ⟪g,B f⟫ = ⟪f,B g⟫ := by rw [real_inner_comm,sym_inner hp.isSelfAdjoint.star_eq]
  have h₁ := hp.inner_nonneg_right (⟪g,one⟫ • f - ⟪f,one⟫ • g)
  have h₂ := hp.inner_nonneg_right (⟪g,one⟫ • f + ⟪f,one⟫ • g)
  simp only [map_add,map_sub,map_smul,inner_add_left,inner_sub_left,inner_add_right,
    inner_sub_right,real_inner_smul_left,real_inner_smul_right,hh] at h₁ h₂
  apply le_of_mul_le_mul_left _ (mul_pos hf' hg')
  rw [← abs_of_pos (mul_pos hf' hg'),← abs_mul,abs_of_pos (mul_pos hf' hg')]
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (h f hf) (sq_nonneg ⟪g,one⟫),
    mul_le_mul_of_nonneg_left (h g hg) (sq_nonneg ⟪f,one⟫)]

lemma norm_bound (h : Bound B c) (hc : 0 ≤ c) {f : H} (hf : 0 ≤ f) :
    ‖B f‖ ≤ c * ⟪f,one⟫ := by
  by_cases hz : B f = 0
  · rw [hz,norm_zero]; exact mul_nonneg hc (inner_nn hf one_nonneg)
  have ht := bound_test h (B f) f
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),abs_of_nonneg hf] at ht
  have hi := (abs_le.mp (abs_real_inner_le_norm |B f| Kernel.one)).2
  rw [norm_abs_eq_norm,one_norm,mul_one] at hi
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  linarith only [ht,mul_le_mul_of_nonneg_left hi (mul_nonneg hc (inner_nn hf one_nonneg))]

lemma correction_bounded (hb : Bounded V) (hs : star V = V) : Bounded (correction V) := by
  obtain ⟨c,hc,h⟩ := hb
  have hr := correction_root hs
  refine ⟨c^2/2,by positivity,bound_of_diag hr.pos ?_⟩
  intro f hf
  have he : ⟪f,(V*V) f⟫ = ‖V f‖^2 := by simpa only [hs] using inner_mul_star_self V f
  rw [← hr.square,add_apply,add_apply,inner_add_right,inner_add_right] at he
  have hp := (pos_square (correction_sym hs)).inner_nonneg_right f
  linarith only [he,hp,pow_le_pow_left₀ (norm_nonneg _) (norm_bound h hc hf) 2]

lemma scaled_bounded (hb : Bounded B) (a : ℝ) : Bounded (a • B) := by
  obtain ⟨c,hc,h⟩ := hb
  refine ⟨|a| * c,by positivity,bound_iff.mpr ?_⟩
  intro f g hf hg
  rw [smul_apply,real_inner_smul_right,abs_mul]
  linarith only [mul_le_mul_of_nonneg_left (bound_iff.mp h f g hf hg) (abs_nonneg a)]

lemma sub_J_bounded (hb : Bounded B) : Bounded (J-B) := by
  obtain ⟨c,hc,h⟩ := hb
  refine ⟨1+c,by positivity,bound_iff.mpr ?_⟩
  intro f g hf hg
  rw [sub_apply,inner_sub_right,J_inner]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (mul_nonneg (inner_nn hf one_nonneg) (inner_nn hg one_nonneg))]
  linarith only [bound_iff.mp h f g hf hg]

end SC.First
