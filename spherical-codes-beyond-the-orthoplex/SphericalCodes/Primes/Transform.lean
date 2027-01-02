import SphericalCodes.Primes.Series

/-!
# A short-interval form of the Tauberian argument

Test the absolutely convergent series on Re s > 1. At fixed x let
Re s approach one. The pole gives the integral on the half-line
and the continuous remainder is tested on a compact set. As x tends
to infinity the latter term tends to zero by Riemann–Lebesgue.
-/

noncomputable section
open MeasureTheory FourierTransform Complex Set Filter
open scoped Real Topology LSeries.notation
namespace SC.Primes

def tested (F : ℝ → ℂ) (x σ : ℝ) :=
  ∫ t : ℝ, L ↗primes (line σ t) * shifted F x t

private def rest (F : ℝ → ℂ) (x σ : ℝ) :=
  ∫ t : ℝ, correction (line σ t) * shifted F x t

private lemma shifts {F : ℝ → ℂ} (hc : Continuous F) (x : ℝ) :
    Continuous (shifted F x) := by unfold shifted phase; fun_prop

private lemma compact_shift {F : ℝ → ℂ} (hs : HasCompactSupport F) (x : ℝ) :
    HasCompactSupport (shifted F x) := hs.mul_left (f := fun t => phase t (-x))

private lemma corr {σ : ℝ} (hσ : 0 ≤ σ) :
    Continuous (fun t => correction (line σ t)) :=
  correction_continuous.comp_continuous (line_cont _)
    (fun t => show 1 ≤ (line σ t).re by simpa)

private lemma rest_limit {F : ℝ → ℂ} (hc : Continuous F) (hs : HasCompactSupport F) (x : ℝ) :
    Tendsto (rest F x) (𝓝[>] 0) (𝓝 (rest F x 0)) := by
  have h : ContinuousOn (rest F x) (Ici 0) := by
    unfold rest
    apply continuousOn_integral_of_compact_support (k := tsupport F) hs.isCompact
    · have hline : Continuous (fun p : ℝ × ℝ => line p.1 p.2) := by unfold line; fun_prop
      have hto : MapsTo (fun p : ℝ × ℝ => line p.1 p.2) (Ici 0 ×ˢ univ)
          {s : ℂ | 1 ≤ s.re} := by
        intro p hp
        simpa using hp.1
      exact (correction_continuous.comp hline.continuousOn hto).mul
        ((shifts hc x).comp continuous_snd).continuousOn
    · intro σ t _ ht
      have hz : F t = 0 := not_not.mp fun h => ht (subset_tsupport F (Function.mem_support.mpr h))
      simp [shifted,hz]
  exact (h 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)

private lemma rest_infty (F : ℝ → ℂ) :
    Tendsto (fun x => rest F x 0) atTop (𝓝 0) := by
  let f t := correction (line 0 t) * F t
  have ht := ((Real.zero_at_infty_fourier f).mono_left atBot_le_cocompact).comp
    tendsto_neg_atTop_atBot
  refine ht.congr fun x => ?_
  change 𝓕 f (-x) = _
  rw [transform]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp [shifted, f,mul_left_comm]

private lemma split_integral {F : ℝ → ℂ} (hc : Continuous F) (hs : HasCompactSupport F)
    (x : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    tested F x σ = rest F x σ + (2:ℂ)⁻¹ *
      (∫ t : ℝ, ((σ:ℂ) + freq t)⁻¹ * shifted F x t) := by
  have hp : Continuous (fun t => ((σ:ℂ) + freq t)⁻¹) := by
    apply Continuous.inv₀ (continuous_const.add continuous_freq)
    intro t he
    have := congrArg Complex.re he
    simp [freq] at this
    exact hσ.ne' this
  have hi₁ : Integrable (fun t => correction (line σ t) * shifted F x t) :=
    ((corr hσ.le).mul (shifts hc x)).integrable_of_hasCompactSupport
      (compact_shift hs x).mul_left
  have hi₂ : Integrable (fun t => ((2:ℂ)⁻¹ * ((σ:ℂ) + freq t)⁻¹) * shifted F x t) :=
    ((continuous_const.mul hp).mul (shifts hc x)).integrable_of_hasCompactSupport
      (compact_shift hs x).mul_left
  unfold tested rest
  simp_rw [series_eq σ _ hσ, add_mul]
  rw [integral_add hi₁ hi₂, ← integral_const_mul]
  simp only [mul_assoc]

theorem positive {F : ℝ → ℂ} (hc : Continuous F) (hs : HasCompactSupport F)
    (hi : Integrable (𝓕 F)) (hp : 0 < (F 0).re) :
    ∀ᶠ x : ℝ in atTop, ∃ σ : ℝ, 0 < σ ∧ 0 < (tested F x σ).re := by
  have ht := (rest_infty F).add ((main_limit hc hs hi).const_mul ((2:ℂ)⁻¹))
  have hpos : 0 < ((0:ℂ) + (2:ℂ)⁻¹ * F 0).re := by
    simp [Complex.mul_re,hp]
  filter_upwards [(Complex.continuous_re.continuousAt.tendsto.comp ht).eventually
    (lt_mem_nhds hpos)] with x hx
  have hu := (rest_limit hc hs x).add ((limit_pole hc hs hi x).const_mul ((2:ℂ)⁻¹))
  have hx' : 0 < (rest F x 0 + (2:ℂ)⁻¹ * main F x).re := hx
  have he := (Complex.continuous_re.continuousAt.tendsto.comp hu).eventually (lt_mem_nhds hx')
  obtain ⟨σ,hσ,hv⟩ := (he.and (show ∀ᶠ σ : ℝ in 𝓝[>] 0, 0 < σ from self_mem_nhdsWithin)).exists
  exact ⟨σ,hv,by rw [split_integral hc hs x hv]; exact hσ⟩

private def coeff (σ : ℝ) (n : ℕ) := primes n / (n:ℝ) ^ (1+σ)

private lemma coeff_pos (σ : ℝ) (n : ℕ) : 0 ≤ coeff σ n :=
  div_nonneg (primes_nonneg n) (by positivity)

lemma tested_sum {F : ℝ → ℂ} (hc : Continuous F) (hs : HasCompactSupport F)
    (x : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    HasSum (fun n : ℕ => (primes n / (n:ℝ)^(1+σ)) * (𝓕 F (Real.log n - x)).re)
      (tested F x σ).re := by
  let Y (n : ℕ) (t : ℝ) := (coeff σ n : ℂ) * (phase t (Real.log n - x) * F t)
  have hi (n : ℕ) : Integrable (Y n) :=
    (show Continuous (Y n) by unfold Y phase; fun_prop).integrable_of_hasCompactSupport
      ((hs.mul_left (f := fun t => phase t (Real.log n - x))).mul_left
        (f := fun _ => (coeff σ n : ℂ)))
  have hsum : Summable (fun n => ∫ t, ‖Y n t‖) := by
    refine ((coeff_sum hσ).mul_right (∫ t, ‖F t‖)).congr ?_
    intro n
    change coeff σ n * (∫ t, ‖F t‖) = _
    simp only [Y,norm_mul,norm_phase,one_mul,norm_real,Real.norm_eq_abs,
      abs_of_nonneg (coeff_pos _ _),integral_const_mul]
  have he (t : ℝ) : ∑' n, Y n t = L ↗primes (line σ t) * shifted F x t := by
    have hv : Summable (LSeries.term ↗primes (line σ t)) := primes_sum _ (by simpa)
    rw [LSeries,← hv.tsum_mul_right]
    refine tsum_congr fun n => ?_
    rw [term_factor]
    simp only [Y,sub_eq_add_neg,phase_mul,shifted,coeff,mul_assoc]
  have h := Complex.hasSum_re (hasSum_integral_of_summable_integral_norm hi hsum)
  simp_rw [he] at h
  refine h.congr_fun (fun n => ?_)
  rw [show (∫ t : ℝ, Y n t) =
      (coeff σ n:ℂ) * 𝓕 F (Real.log n - x) by rw [transform,← integral_const_mul],
    Complex.re_ofReal_mul]
  rfl

end SC.Primes
