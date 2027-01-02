import SphericalCodes.Kernel.Correspondence

/-! # Pointwise formulas for the kernel representation -/

noncomputable section
namespace SC.Kernel
open MeasureTheory Filter ContinuousLinearMap
open scoped RealInnerProductSpace

variable {B : Op} {b c : Square}

/-- The test-function definition recovers the integral operator almost everywhere. -/
theorem Represents.apply_ae (hb : Represents B b) (g : H) :
    ∀ᵐ x ∂μ, B g x = ∫ y, g y * b (x,y) ∂μ := by
  have hu := (Lp.memLp (B g)).integrable (by norm_num)
  have hv : Integrable (fun x => ∫ y, g y * b (x,y) ∂μ) μ :=
    (((Lp.memLp g).comp_snd μ).integrable_mul (Lp.memLp b)).integral_prod_left
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => hu.integrableOn) (fun _ _ _ => hv.integrableOn) ?_
  intro s hs hμs
  let f : H := indicatorConstLp 2 hs hμs.ne (1:ℝ)
  have he : ∀ᵐ x ∂μ, f x = s.indicator (fun _ => (1:ℝ)) x := indicatorConstLp_coeFn
  have hi (w : ℝ → ℝ) : (∫ x, f x * w x ∂μ) = ∫ x in s, w x ∂μ := by
    rw [← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    by_cases hxs : x ∈ s <;> simp [hx,hxs]
  rw [← hi,← hi,← hb.integral]
  simp only [L2.inner_def,Real.inner_apply]

/-- Transposition on the square corresponds to the Hilbert-space adjoint. -/
theorem Represents.adjoint (hb : Represents B b)
    (hc : ∀ᵐ z ∂μ.prod μ, c z = b z.swap) : Represents (star B) c := by
  intro f g
  rw [star_eq_adjoint,adjoint_inner_right,real_inner_comm,hb]
  simp only [L2.inner_def,Real.inner_apply]
  rw [← integral_prod_swap]
  apply integral_congr_ae
  filter_upwards [hc,tensor_ae f g,
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae (tensor_ae g f)] with z hz ht ht'
  rw [ht,ht',hz]
  simp only [Prod.fst_swap,Prod.snd_swap,mul_comm]

end SC.Kernel
