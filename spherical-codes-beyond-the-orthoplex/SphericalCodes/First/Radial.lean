import SphericalCodes.First.Order

/-! # Scaling a first minimizer down to the antipodal example -/
noncomputable section
namespace SC.First
open SC.Kernel ContinuousLinearMap
open scoped RealInnerProductSpace
variable {V : Op} {z : ℝ}

lemma scale_sym (h : star V = V) (z : ℝ) : star (z • V) = z • V := by
  rw [star_smul,star_trivial,h]

lemma radial (h : star V = V) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (z • correction V - correction (z • V)).IsPositive ∧
    (correction (z • V) - (z^2) • correction V).IsPositive := by
  let X := correction V
  let Y := correction (z • V)
  have hx : Root (V*V) X := correction_root h
  have hy : Root ((z • V)*(z • V)) Y := correction_root (scale_sym h z)
  have hc : X*Y = Y*X := by
    apply hy.comm
    have ht : X*V = V*X := (correction_comm h).symm
    rw [smul_mul_assoc,mul_smul_comm,mul_smul_comm,mul_smul_comm,
      smul_mul_assoc,smul_mul_assoc,← mul_assoc X,ht,mul_assoc V X,ht,mul_assoc]
  have he : Y*Y+Y+Y = (z^2) • (X*X+X+X) := by
    rw [hy.square,hx.square,smul_mul_assoc,mul_smul_comm,smul_smul,sq]
  have hz₂ : 0 ≤ z - z^2 := by nlinarith
  constructor
  · refine root_compare (pos_scale hx.pos hz) hy.pos ?_ ?_
    · rw [smul_mul_assoc,mul_smul_comm,hc]
    · rw [he,smul_mul_assoc,mul_smul_comm,smul_smul,
        show (z*z) • (X*X) + z • X + z • X - z^2 • (X*X+X+X) =
          (2*(z-z^2)) • X by module]
      exact pos_scale hx.pos (by positivity)
  · refine root_compare hy.pos (pos_scale hx.pos (sq_nonneg z)) ?_ ?_
    · rw [smul_mul_assoc,mul_smul_comm,hc]
    · rw [he,smul_mul_assoc,mul_smul_comm,smul_smul,
        show z^2 • (X*X+X+X) - ((z^2*z^2) • (X*X) + z^2 • X + z^2 • X) =
          (z^2*(1-z^2)) • (X*X) by module]
      exact pos_scale (pos_square hx.pos.isSelfAdjoint) (mul_nonneg (sq_nonneg z) (by nlinarith))

lemma Parameter.radial_error (p : Parameter V) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    Bound (z • correction V - correction (z • V)) (2*z*(1-z)) := by
  obtain ⟨h₁,h₂⟩ := radial p.sym hz hz'
  apply bound_of_diag h₁
  intro f hf
  have hu := p.upper f f hf hf
  have hl := p.lower f f hf hf
  have he := h₂.inner_nonneg_right f
  simp only [add_apply,sub_apply,smul_apply,inner_add_right,inner_sub_right,
    real_inner_smul_right] at hu hl he ⊢
  have ht : ⟪f,correction V f⟫ ≤ 2 * ⟪f,one⟫^2 := by linarith only [hu,hl]
  linarith only [he,mul_le_mul_of_nonneg_left ht (show 0 ≤ z-z^2 by nlinarith)]

lemma Parameter.radial_cap (p : Parameter V) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    Upper (correction (z • V) + z • V) (2*z*(2-z)) ∧
    Upper (correction (z • V) - z • V) (2*z*(2-z)) := by
  constructor <;> intro f g hf hg <;>
    have he := (p.radial_error hz hz').2 f g hf hg
  · have hh := p.upper f g hf hg
    simp only [add_apply,sub_apply,smul_apply,neg_apply,inner_add_right,inner_sub_right,
      inner_neg_right,real_inner_smul_right] at hh he ⊢
    linarith only [he,mul_le_mul_of_nonneg_left hh hz]
  · have hh := p.lower f g hf hg
    simp only [sub_apply,smul_apply,neg_apply,inner_sub_right,inner_neg_right,
      real_inner_smul_right] at hh he ⊢
    linarith only [he,mul_le_mul_of_nonneg_left hh hz]

lemma upper_mono {B : Op} {a b : ℝ} (h : Upper B a) (hab : a ≤ b) : Upper B b := by
  intro f g hf hg
  exact (h f g hf hg).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hab (inner_nn hf one_nonneg)) (inner_nn hg one_nonneg))

theorem Parameter.scale (p : Parameter V) (hz : 0 ≤ z) (hz' : z ≤ 1) : Parameter (z • V) := by
  have hu : 2*z*(2-z) ≤ 2 := by nlinarith [sq_nonneg (1-z)]
  obtain ⟨h₁,h₂⟩ := p.radial_cap hz hz'
  exact ⟨scaled_bounded p.bounded z,scale_sym p.sym z,by rw [smul_apply,p.centered,smul_zero],
    upper_mono h₁ hu,upper_mono h₂ hu⟩

lemma correction_zero : correction 0 = 0 := by
  apply (correction_root (star_zero _)).unique
  exact ⟨isPositive_zero,by simp⟩

lemma zero_parameter : Parameter 0 := by
  have hz : Upper 0 2 := fun f g hf hg => by
    rw [zero_apply,inner_zero_right]
    exact mul_nonneg (mul_nonneg (by norm_num) (inner_nn hf one_nonneg)) (inner_nn hg one_nonneg)
  refine ⟨⟨2,by norm_num,hz,by rwa [neg_zero]⟩,star_zero _,zero_apply _,?_,?_⟩ <;>
    simpa only [correction_zero,add_zero,sub_zero]

theorem antipodal : Admissible 1 1 J 0 0 := by
  simpa only [center,mixed,correction_zero,smul_zero,sub_zero] using zero_parameter.admissible

end SC.First
