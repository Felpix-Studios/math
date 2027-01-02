import Mathlib

/-!
# A Fourier test for a short interval

For any δ > 0 construct a smooth compactly supported function F with
positive real part at zero, whose Fourier transform has nonpositive
real part for |y| ≥ δ. We first convolve an even bump with itself.
Adding its second derivative introduces a quadratic factor on the
Fourier side. A dilation gives the requested width.
-/

noncomputable section
open MeasureTheory FourierTransform Complex
open scoped ContDiff Convolution Real ComplexConjugate
namespace SC.Primes

private theorem positive_transform :
    ∃ G : ℝ → ℂ, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧
      0 < (G 0).re ∧ ∀ y, 0 ≤ (𝓕 G y).re := by
  let b : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let g (x : ℝ) : ℂ := b x
  have hs : HasCompactSupport g := b.hasCompactSupport.comp_left
    (show Complex.ofReal 0 = 0 by simp)
  have hc : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hi : Integrable g := hc.continuous.integrable_of_hasCompactSupport hs
  let G := g ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g
  have hG : G = g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g := rfl
  refine ⟨G, hs.contDiff_convolution_right _ hi.locallyIntegrable hc,
    hs.convolution _ hs, ?_, ?_⟩
  · have hb : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
    have hbi : Integrable (fun x => b x * b x) :=
      (b.continuous.mul b.continuous).integrable_of_hasCompactSupport
        (b.hasCompactSupport.mul_left (f := fun x => b x))
    have hp := integral_pos_of_integrable_nonneg_nonzero
      (b.continuous.mul b.continuous) hbi (fun x => mul_self_nonneg _)
      (x := 0) (by simp [hb])
    rw [hG, convolution_mul]
    simpa [g, b.neg, ← Complex.ofReal_mul, integral_complex_ofReal] using hp
  · intro y
    have hreal : conj (𝓕 g y) = 𝓕 g y := by
      rw [Real.fourier_real_eq_integral_exp_smul, ← integral_conj]
      conv_rhs => rw [← integral_neg_eq_self]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [g,b.neg,smul_eq_mul,map_mul,Complex.conj_ofReal,← Complex.exp_conj,
        Complex.conj_I]
      congr 2
      push_cast
      ring
    rw [hG,Real.fourier_mul_convolution_eq hi hi,Complex.mul_re,
      Complex.conj_eq_iff_im.mp hreal]
    simpa using mul_self_nonneg (𝓕 g y).re

private lemma fourier_test_formula {G : ℝ → ℂ} (hc : ContDiff ℝ ∞ G)
    (hs : HasCompactSupport G) (r y : ℝ) :
    (𝓕 (fun t => (r:ℂ)^2 * G t + deriv (deriv G) t) y).re =
      (r^2 - (2 * Real.pi * y)^2) * (𝓕 G y).re := by
  have h₁ := contDiff_infty_iff_deriv.mp hc
  have h₂ := contDiff_infty_iff_deriv.mp h₁.2
  have hi : Integrable G := hc.continuous.integrable_of_hasCompactSupport hs
  have hi' : Integrable (deriv G) :=
    h₁.2.continuous.integrable_of_hasCompactSupport hs.deriv
  have hi'' : Integrable (deriv (deriv G)) :=
    h₂.2.continuous.integrable_of_hasCompactSupport hs.deriv.deriv
  have he : 𝓕 (fun t => (r:ℂ)^2 * G t + deriv (deriv G) t) y =
      (r:ℂ)^2 * 𝓕 G y + 𝓕 (deriv (deriv G)) y := by
    simp only [Real.fourier_eq, smul_add]
    rw [integral_add ((Real.fourierIntegral_convergent_iff y).mpr (hi.const_mul _))
        ((Real.fourierIntegral_convergent_iff y).mpr hi''), ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp [Circle.smul_def,mul_left_comm]
  rw [he,Real.fourier_deriv hi' h₂.1 hi'',Real.fourier_deriv hi h₁.1 hi']
  simp [smul_eq_mul,Complex.mul_re,Complex.mul_im,pow_two]
  ring

private lemma dilate (G : ℝ → ℂ) {d : ℝ} (hd : 0 < d) (y : ℝ) :
    𝓕 (fun t => G (d⁻¹ * t)) y = d • 𝓕 G (d*y) := by
  rw [Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul]
  have he := Measure.integral_comp_mul_left
    (fun t : ℝ => Complex.exp (↑(-2 * Real.pi * t * (d*y)) * Complex.I) • G t) d⁻¹
  rw [inv_inv, abs_of_pos hd] at he
  refine Eq.trans ?_ he
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [show -2 * Real.pi * (d⁻¹ * t) * (d*y) = -2 * Real.pi * t * y by field_simp]

private lemma smooth_integrable {F : ℝ → ℂ}
    (hc : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) : Integrable (𝓕 F) := by
  let f := hs.toSchwartzMap hc
  have hi := (𝓕 f).integrable (μ := volume)
  rw [SchwartzMap.fourier_coe] at hi
  exact hi

private lemma positive_zero {x y : ℂ} {r : ℝ} (hx : 0 < x.re) (hr : 1 < r)
    (hy : -y.re / x.re < r) : 0 < ((r:ℂ)^2 * x + y).re := by
  rw [Complex.add_re,← Complex.ofReal_pow,Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have h := (div_lt_iff₀ hx).mp hy
  linarith [mul_le_mul_of_nonneg_right (show r ≤ r^2 by nlinarith) hx.le]

private lemma outside {G : ℝ → ℂ} {δ d r : ℝ} (hδ : 0 < δ) (hd : d = r / δ)
    (hr : 0 < r) (hc : ContDiff ℝ ∞ G) (hs : HasCompactSupport G)
    (ha : ∀ y, 0 ≤ (𝓕 G y).re) (y : ℝ) (hy : δ ≤ |y|) :
    (𝓕 (fun t => (r:ℂ)^2 * G (d⁻¹*t) + deriv (deriv G) (d⁻¹*t)) y).re ≤ 0 := by
  have hp : 0 < d := hd.symm ▸ div_pos hr hδ
  have hmul : r ≤ |d*y| := by
    rw [abs_mul, abs_of_pos hp, hd]
    exact (div_mul_cancel₀ r hδ.ne').ge.trans (mul_le_mul_of_nonneg_left hy (div_pos hr hδ).le)
  have hv : r^2 ≤ (2 * Real.pi * (d*y))^2 := by
    rw [sq_le_sq, abs_of_pos hr, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact hmul.trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three]))
  rw [dilate (fun t => (r:ℂ)^2 * G t + deriv (deriv G) t) hp,
    Complex.real_smul,Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, fourier_test_formula hc hs]
  exact mul_nonpos_of_nonneg_of_nonpos hp.le
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) (ha _))

private lemma dilated_smooth {G : ℝ → ℂ} (d r : ℝ) (hc : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun t => (r:ℂ)^2 * G (d⁻¹*t) + deriv (deriv G) (d⁻¹*t)) := by
  have h1 := (contDiff_infty_iff_deriv.mp hc).2
  have h2 := (contDiff_infty_iff_deriv.mp h1).2
  have hl : ContDiff ℝ ∞ (fun t : ℝ => d⁻¹*t) := contDiff_const.mul contDiff_id
  exact (contDiff_const.mul (hc.comp hl)).add (h2.comp hl)

private lemma dilated_compact {G : ℝ → ℂ} {d : ℝ} (r : ℝ)
    (hd : 0 < d) (hs : HasCompactSupport G) :
    HasCompactSupport (fun t => (r:ℂ)^2 * G (d⁻¹*t) + deriv (deriv G) (d⁻¹*t)) := by
  have h1 : HasCompactSupport (fun t => G (d⁻¹*t)) := hs.comp_homeomorph (Homeomorph.mulLeft₀ d⁻¹ (inv_ne_zero hd.ne'))
  have h2 : HasCompactSupport (fun t => deriv (deriv G) (d⁻¹*t)) :=
    hs.deriv.deriv.comp_homeomorph (Homeomorph.mulLeft₀ d⁻¹ (inv_ne_zero hd.ne'))
  exact (h1.mul_left (f := fun _ => (r:ℂ)^2)).add h2

/-- A smooth test whose Fourier transform rules out contributions
away from a prescribed neighborhood of zero. -/
theorem test_exists (δ : ℝ) (hδ : 0 < δ) :
    ∃ F : ℝ → ℂ, Continuous F ∧ HasCompactSupport F ∧ Integrable (𝓕 F) ∧
      0 < (F 0).re ∧ ∀ y, δ ≤ |y| → (𝓕 F y).re ≤ 0 := by
  obtain ⟨G,hc,hs,h0,ha⟩ := positive_transform
  obtain ⟨r,hr⟩ := exists_gt (max 1 (-(deriv (deriv G) 0).re / (G 0).re))
  obtain ⟨hr,hz⟩ := max_lt_iff.mp hr
  have hr' : 0 < r := by linarith
  let d := r/δ
  have hd : 0 < d := by unfold d; positivity
  let H t := (r:ℂ)^2 * G t + deriv (deriv G) t
  let F (t : ℝ) := H (d⁻¹ * t)
  have hF := dilated_smooth d r hc
  have hF' := dilated_compact r hd hs
  refine ⟨F,hF.continuous,hF',smooth_integrable hF hF',?_,outside hδ (d := d) rfl hr' hc hs ha⟩
  change 0 < (H (d⁻¹*0)).re
  rw [mul_zero]
  exact positive_zero h0 hr hz

end SC.Primes
