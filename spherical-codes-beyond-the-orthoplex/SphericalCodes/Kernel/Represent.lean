import SphericalCodes.Kernel.Tensor
import SphericalCodes.Kernel.Rectangle

/-!
# Representation by actual kernels on the unit square

The identity is tested on every pair of L² functions. Fubini gives the
usual iterated integral. The test definition also gives the equivalence
of order bounds and almost-everywhere inequalities on the square.
-/

noncomputable section
namespace SC.Kernel
open MeasureTheory Filter ContinuousLinearMap
open scoped RealInnerProductSpace Topology

def Represents (B : Op) (b : Square) : Prop :=
  ∀ f g : H, ⟪f,B g⟫ = ⟪tensor f g,b⟫

variable {A B : Op} {a b : Square}

theorem Represents.integral (h : Represents B b) (f g : H) :
    ⟪f,B g⟫ = ∫ x, f x * (∫ y, g y * b (x,y) ∂μ) ∂μ :=
  (h f g).trans (tensor_integral f g b)

theorem Represents.unique (ha : Represents B a) (hb : Represents B b) : a = b :=
  tensor_ext (fun f g => (ha f g).symm.trans (hb f g))

theorem Represents.unique_op (ha : Represents A b) (hb : Represents B b) : A = B := by
  apply ContinuousLinearMap.ext
  intro g
  exact ext_inner_left ℝ fun f => (ha f g).trans (hb f g).symm

theorem Represents.add (ha : Represents A a) (hb : Represents B b) :
    Represents (A+B) (a+b) := by
  intro f g
  rw [add_apply,inner_add_right,inner_add_right,ha,hb]

theorem Represents.sub (ha : Represents A a) (hb : Represents B b) :
    Represents (A-B) (a-b) := by
  intro f g
  rw [sub_apply,inner_sub_right,inner_sub_right,ha,hb]

theorem Represents.smul (ha : Represents A a) (r : ℝ) :
    Represents (r • A) (r • a) := by
  intro f g
  rw [smul_apply,real_inner_smul_right,real_inner_smul_right,ha]

theorem Represents.neg (ha : Represents A a) : Represents (-A) (-a) := by
  intro f g
  rw [neg_apply,inner_neg_right,inner_neg_right,ha]

theorem represents_zero : Represents 0 0 := by
  intro f g
  simp

theorem represents_tensor (x y : H) :
    Represents (InnerProductSpace.rankOne ℝ x y) (tensor x y) := by
  intro f g
  rw [InnerProductSpace.rankOne_apply,real_inner_smul_right,tensor_inner,
    real_inner_comm y g,mul_comm]

theorem represents_lift {m : ℕ} (B : Mat m) :
    Represents (lift B) (∑ i, ∑ j, B i j • tensor (e m i) (e m j)) := by
  intro f g
  rw [lift_inner]
  simp only [inner_sum,real_inner_smul_right,tensor_inner]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm f,real_inner_comm g]
  ring

lemma square_inner_nn {u v : Square} (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ ⟪u,v⟫ := by
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [Lp.coeFn_zero ℝ 2 (μ.prod μ), (Lp.coeFn_le _ _).mpr hu,
    (Lp.coeFn_le _ _).mpr hv] with x hx ha hb
  rw [hx, Pi.zero_apply] at ha hb
  rw [Real.inner_apply]
  exact mul_nonneg ha hb

theorem Represents.upper_iff (hb : Represents B b) (c : ℝ) :
    Upper B c ↔ b ≤ c • tensor one one := by
  constructor
  · intro h
    apply tensor_le
    intro f g hf hg
    rw [← hb,real_inner_smul_right,tensor_inner,← mul_assoc]
    exact h f g hf hg
  · intro h f g hf hg
    have hi := square_inner_nn (tensor_nonneg hf hg) (sub_nonneg.mpr h)
    rw [inner_sub_right,← hb,real_inner_smul_right,tensor_inner,← mul_assoc] at hi
    exact sub_nonneg.mp hi

theorem Represents.upper_ae (hb : Represents B b) (c : ℝ) :
    Upper B c ↔ ∀ᵐ z ∂μ.prod μ, b z ≤ c := by
  have he : ∀ᵐ z ∂μ.prod μ, (c • tensor one one : Square) z = c := by
    filter_upwards [Lp.coeFn_smul c (tensor one one),tensor_ae one one,
      Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_const 2 μ (1:ℝ)),
      Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_const 2 μ (1:ℝ))] with z hs ht h₁ h₂
    rw [hs,Pi.smul_apply,ht,show one z.1 = 1 from h₁,show one z.2 = 1 from h₂]
    simp
  rw [hb.upper_iff,← Lp.coeFn_le]
  exact eventually_congr (he.mono fun x hx => by simp [hx])

theorem Represents.bound_ae (hb : Represents B b) (c : ℝ) :
    Bound B c ↔ ∀ᵐ z ∂μ.prod μ, |b z| ≤ c := by
  rw [Bound,hb.upper_ae,hb.neg.upper_ae,← eventually_and]
  apply eventually_congr
  filter_upwards [Lp.coeFn_neg b] with z hz
  rw [hz,Pi.neg_apply,abs_le,neg_le,and_comm]

end SC.Kernel
