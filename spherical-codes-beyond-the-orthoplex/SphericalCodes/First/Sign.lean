import SphericalCodes.Kernel.Intervals

/-! # Orientation by a measurable sign function -/
noncomputable section
namespace SC.First
open SC.Kernel MeasureTheory Filter ContinuousLinearMap
open scoped RealInnerProductSpace

/-- The orientation is a function equal to ±1 almost everywhere. -/
structure Sign where
  val : H
  unit : |val| = one

namespace Sign
variable (u : Sign)

lemma unit_ae : ∀ᵐ x ∂μ, |u.val x| = 1 := by
  have h := Lp.coeFn_abs u.val
  rw [u.unit] at h
  exact h.symm.trans (Lp.coeFn_const 2 μ (1:ℝ))

lemma mul_mem (f : H) : MemLp (fun x => u.val x * f x) 2 μ := by
  apply (Lp.memLp f).mono ((Lp.aestronglyMeasurable u.val).mul (Lp.aestronglyMeasurable f))
  filter_upwards [u.unit_ae] with x hx
  simp [Real.norm_eq_abs,hx]

def mul (f : H) : H := (u.mul_mem f).toLp _

lemma coe_mul (f : H) : ⇑(u.mul f) =ᵐ[μ] fun x => u.val x * f x :=
  (u.mul_mem f).coeFn_toLp

lemma abs_mul_eq (f : H) : |u.mul f| = |f| := by
  apply Lp.ext
  filter_upwards [u.unit_ae,Lp.coeFn_abs (u.mul f),Lp.coeFn_abs f,u.coe_mul f]
    with x hx ha hb hc
  rw [ha,hb,hc,abs_mul,hx,one_mul]

def iso : H →ₗᵢ[ℝ] H where
  toFun := u.mul
  map_add' f g := by
    apply Lp.ext
    filter_upwards [u.coe_mul (f+g),Lp.coeFn_add f g,Lp.coeFn_add (u.mul f) (u.mul g),
      u.coe_mul f,u.coe_mul g] with x ha hb hc hd he
    simp only [ha,hb,hc,hd,he,Pi.add_apply,mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [u.coe_mul (c • f),Lp.coeFn_smul c f,Lp.coeFn_smul c (u.mul f),
      u.coe_mul f] with x ha hb hc hd
    simp only [ha,hb,hc,hd,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring
  norm_map' f := by
    change ‖u.mul f‖ = ‖f‖
    rw [← norm_abs_eq_norm,u.abs_mul_eq,norm_abs_eq_norm]

def op : Op := u.iso.toContinuousLinearMap

lemma coe_op (f : H) : ⇑(u.op f) =ᵐ[μ] fun x => u.val x * f x := u.coe_mul f
lemma abs_op (f : H) : |u.op f| = |f| := u.abs_mul_eq f
lemma op_norm (f : H) : ‖u.op f‖ = ‖f‖ := u.iso.norm_map f
lemma op_inner (f g : H) : ⟪u.op f,u.op g⟫ = ⟪f,g⟫ := u.iso.inner_map_map _ _

lemma op_one : u.op one = u.val := by
  apply Lp.ext
  filter_upwards [u.coe_op one,Lp.coeFn_const 2 μ (1:ℝ)] with x ha hb
  change one x = 1 at hb
  rw [ha,hb,mul_one]

lemma op_op (f : H) : u.op (u.op f) = f := by
  apply Lp.ext
  filter_upwards [u.unit_ae,u.coe_op (u.op f),u.coe_op f] with x hx ha hb
  have h : u.val x * u.val x = 1 := by rw [← sq,← sq_abs,hx,one_pow]
  rw [ha,hb,← mul_assoc,h,one_mul]

lemma op_mul : u.op * u.op = 1 := ContinuousLinearMap.ext u.op_op

lemma op_move (f g : H) : ⟪u.op f,g⟫ = ⟪f,u.op g⟫ := by
  simpa only [u.op_op] using u.op_inner f (u.op g)

lemma op_star : star u.op = u.op := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℝ
  intro g
  rw [star_eq_adjoint,adjoint_inner_left,u.op_move]

def trivial : Sign := ⟨one,abs_of_nonneg one_nonneg⟩

lemma trivial_op : trivial.op = 1 := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [trivial.coe_op f,Lp.coeFn_const 2 μ (1:ℝ)] with x ha hb
  change trivial.val x = 1 at hb
  rw [ha,hb,one_mul]
  rfl

end Sign
end SC.First
