import Mathlib

/-!
# The simple pole under a Fourier test

The pole at one is the transform of a decaying exponential on the
positive half-line. First remove the exponential weight, then let the
center of the logarithmic interval go to infinity. Fourier inversion
evaluates the resulting integral at zero.
-/

noncomputable section
open MeasureTheory FourierTransform Complex Set Filter
open scoped Real Topology RealInnerProductSpace
namespace SC.Primes

def freq (t : ℝ) : ℂ := ↑(2 * Real.pi * t) * Complex.I
def phase (t y : ℝ) := Complex.exp (-freq t * y)
def shifted (F : ℝ → ℂ) (x t : ℝ) := phase t (-x) * F t

lemma norm_phase (t y : ℝ) : ‖phase t y‖ = 1 := by
  simp [phase,freq,Complex.norm_exp]

@[fun_prop] lemma continuous_freq : Continuous freq := by unfold freq; fun_prop

lemma phase_mul (t y z : ℝ) : phase t (y+z) = phase t y * phase t z := by
  rw [phase,phase,phase,ofReal_add,mul_add,Complex.exp_add]

lemma transform (F : ℝ → ℂ) (x : ℝ) :
    𝓕 F x = ∫ t, phase t x * F t := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [phase,freq,smul_eq_mul]
  congr 2
  push_cast
  ring

lemma transform_shifted (F : ℝ → ℂ) (x u : ℝ) :
    𝓕 (shifted F x) u = 𝓕 F (u-x) := by
  rw [transform, transform, sub_eq_add_neg]
  simp only [shifted,phase_mul,mul_assoc]

lemma shifted_integrable {F : ℝ → ℂ} (hc : Continuous F) (hs : HasCompactSupport F)
    (x : ℝ) : Integrable (shifted F x) := by
  apply Continuous.integrable_of_hasCompactSupport
  · unfold shifted phase; fun_prop
  · exact hs.mul_left (f := fun t => phase t (-x))

private def half (σ : ℝ) := (Ioi (0:ℝ)).indicator (fun u : ℝ => Complex.exp (-(σ:ℂ) * u))

private lemma half_integrable {σ : ℝ} (hσ : 0 < σ) : Integrable (half σ) := by
  rw [half,integrable_indicator_iff measurableSet_Ioi]
  exact integrableOn_exp_mul_complex_Ioi (by simpa) _

private lemma half_fourier {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    𝓕 (half σ) t = ((σ:ℂ) + freq t)⁻¹ := by
  rw [transform,half]
  rw [show (fun u : ℝ => phase u t * (Ioi (0:ℝ)).indicator
      (fun u : ℝ => Complex.exp (-(σ:ℂ) * u)) u) =
      (Ioi (0:ℝ)).indicator (fun u : ℝ => phase u t * Complex.exp (-(σ:ℂ) * u)) from
        funext fun u => (Set.indicator_mul_right (i := u) (Ioi 0)
          (fun v => phase v t) (fun v => Complex.exp (-(σ:ℂ)*v))).symm]
  rw [integral_indicator measurableSet_Ioi]
  let a := -((σ:ℂ) + freq t)
  have ha : a.re < 0 := by simp [a,freq,hσ]
  have he (u : ℝ) : phase u t * Complex.exp (-(σ:ℂ) * u) = Complex.exp (a * u) := by
    rw [phase, ← Complex.exp_add]
    unfold a freq
    congr 1
    push_cast
    ring
  simp_rw [he]
  rw [integral_exp_mul_complex_Ioi ha]
  simp only [a,ofReal_zero,mul_zero,exp_zero,neg_div_neg_eq,one_div]

private lemma pole_identity {F : ℝ → ℂ} (hc : Continuous F) (hs : HasCompactSupport F)
    (x : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ t : ℝ, ((σ:ℂ) + freq t)⁻¹ * shifted F x t) =
      ∫ u : ℝ in Ioi 0, Complex.exp (-(σ:ℂ)*u) * 𝓕 F (u-x) := by
  have he : (∫ t : ℝ, 𝓕 (half σ) t * shifted F x t) =
      ∫ u : ℝ, half σ u * 𝓕 (shifted F x) u := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner (half_integrable hσ) (shifted_integrable hc hs x)
  simp_rw [half_fourier hσ,transform_shifted] at he
  rw [he,half]
  simp_rw [← Set.indicator_mul_left (Ioi (0:ℝ)) _ (fun u => 𝓕 F (u-x))]
  exact integral_indicator measurableSet_Ioi

def main (F : ℝ → ℂ) (x : ℝ) := ∫ u : ℝ in Ioi 0, 𝓕 F (u-x)

lemma limit_pole {F : ℝ → ℂ} (hc : Continuous F) (hs : HasCompactSupport F)
    (hi : Integrable (𝓕 F)) (x : ℝ) :
    Tendsto (fun σ : ℝ => ∫ t : ℝ, ((σ:ℂ) + freq t)⁻¹ * shifted F x t)
      (𝓝[>] 0) (𝓝 (main F x)) := by
  have hu : Integrable (fun u => 𝓕 F (u-x)) (volume.restrict (Ioi 0)) :=
    (hi.comp_sub_right x).integrableOn
  have ht : Tendsto (fun σ : ℝ => ∫ u : ℝ in Ioi 0,
      Complex.exp (-(σ:ℂ)*u) * 𝓕 F (u-x)) (𝓝[>] 0) (𝓝 (main F x)) := by
    unfold main
    apply tendsto_integral_filter_of_dominated_convergence (fun u => ‖𝓕 F (u-x)‖)
    · exact Eventually.of_forall fun σ =>
        (show Continuous (fun u : ℝ => Complex.exp (-(σ:ℂ)*u)) by fun_prop).aestronglyMeasurable.mul
          hu.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu'
      rw [norm_mul]
      apply mul_le_of_le_one_left (norm_nonneg _)
      simp only [Complex.norm_exp,Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero,sub_zero,Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt hσ)) (le_of_lt hu')
    · exact hu.norm
    · refine Eventually.of_forall fun u => ?_
      have hc' : Continuous (fun σ : ℝ => Complex.exp (-(σ:ℂ)*u) * 𝓕 F (u-x)) := by fun_prop
      simpa using hc'.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := (0:ℝ)))
  exact ht.congr' (by filter_upwards [self_mem_nhdsWithin] with σ hσ using
    (pole_identity hc hs x hσ).symm)

lemma main_limit {F : ℝ → ℂ} (hc : Continuous F) (hs : HasCompactSupport F)
    (hi : Integrable (𝓕 F)) : Tendsto (main F) atTop (𝓝 (F 0)) := by
  have he (x : ℝ) : main F x = ∫ u : ℝ in Ioi (-x), 𝓕 F u := by
    unfold main
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_sub_right_eq_self ((Ioi (-x)).indicator (𝓕 F)) x]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp [Set.indicator,show -x < u-x ↔ 0 < u by constructor <;> intro h <;> linarith]
  have hu : (⋃ x : ℝ, Ioi (-x)) = Set.univ := by
    ext u
    simp only [mem_iUnion,mem_Ioi,mem_univ,iff_true]
    exact ⟨1-u,by linarith⟩
  have ht := tendsto_setIntegral_of_monotone (μ := volume) (f := 𝓕 F)
    (s := fun x : ℝ => Ioi (-x)) (fun _ => measurableSet_Ioi)
    (fun _ _ h => Ioi_subset_Ioi (neg_le_neg h)) hi.integrableOn
  have hx : (∫ u, 𝓕 F u) = F 0 := by
    have h := congrFun (hc.fourierInv_fourier_eq (hc.integrable_of_hasCompactSupport hs) hi) 0
    simpa [Real.fourierInv_eq] using h
  rw [hu,setIntegral_univ,hx] at ht
  exact ht.congr (fun x => (he x).symm)

end SC.Primes
