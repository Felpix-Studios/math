import SphericalCodes.Primes.Pole

/-!
# The series restricted to primes congruent to three modulo four

Mathlib provides the pole and continuous remainder for the von Mangoldt
series in a unit residue class. The terms at higher prime powers are
absolutely summable even on the boundary.
-/

noncomputable section
open ArithmeticFunction.vonMangoldt LSeries Complex
open scoped LSeries.notation
namespace SC.Primes

def line (σ t : ℝ) := (1:ℂ) + σ + freq t

@[simp] lemma line_re (σ t : ℝ) : (line σ t).re = 1 + σ := by simp [line,freq]

lemma line_cont (σ : ℝ) : Continuous (line σ) := by unfold line; fun_prop

private abbrev a : ZMod 4 := 3

def primes (n : ℕ) : ℝ := if n.Prime then residueClass a n else 0

private def powers (n : ℕ) : ℝ := if n.Prime then 0 else residueClass a n

lemma primes_nonneg (n : ℕ) : 0 ≤ primes n := by
  unfold primes; split
  · exact residueClass_nonneg _ _
  · exact le_rfl

private lemma powers_nonneg (n : ℕ) : 0 ≤ powers n := by
  unfold powers; split
  · exact le_rfl
  · exact residueClass_nonneg _ _

lemma primes_support (n : ℕ) (hn : primes n ≠ 0) : n.Prime ∧ n % 4 = 3 := by
  have hp : n.Prime := by by_contra h; simp [primes,h] at hn
  have hmod : (n : ZMod 4) = a := by
    by_contra h
    simp [primes,residueClass,Set.indicator,h] at hn
  exact ⟨hp,by simpa [ZMod.val_natCast] using! congrArg ZMod.val hmod⟩

private lemma residue_eq : ↗primes = ↗(residueClass a) - ↗powers := by
  ext n
  by_cases h : n.Prime <;> simp [primes,powers,h]

private lemma powers_term (n : ℕ) (s : ℂ) (hs : 1 ≤ s.re) :
    ‖LSeries.term ↗powers s n‖ ≤ powers n / n := by
  rw [norm_term_eq]
  split
  · exact div_nonneg (powers_nonneg _) (Nat.cast_nonneg _)
  · rename_i hn
    rw [norm_real,Real.norm_eq_abs, abs_of_nonneg (powers_nonneg _)]
    refine div_le_div_of_nonneg_left (powers_nonneg _)
      (by exact_mod_cast Nat.pos_of_ne_zero hn) ?_
    simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ n by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)) hs

private lemma powers_sum (s : ℂ) (hs : 1 ≤ s.re) : LSeriesSummable ↗powers s :=
  Summable.of_norm_bounded (summable_residueClass_non_primes_div a)
    (fun n => powers_term n s hs)

private lemma residue_sum (s : ℂ) (hs : 1 < s.re) :
    LSeriesSummable ↗(residueClass a) s :=
  LSeriesSummable_of_abscissaOfAbsConv_lt_re
    ((abscissaOfAbsConv_residueClass_le_one a).trans_lt (by exact_mod_cast hs))

lemma primes_sum (s : ℂ) (hs : 1 < s.re) : LSeriesSummable ↗primes s := by
  rw [residue_eq]
  exact (residue_sum s hs).sub (powers_sum s hs.le)

private lemma powers_continuous : ContinuousOn (L ↗powers) {s : ℂ | 1 ≤ s.re} := by
  unfold LSeries
  refine continuousOn_tsum (f := fun n s => LSeries.term ↗powers s n) ?_
    (summable_residueClass_non_primes_div a) (fun n s hs => powers_term n s hs)
  intro n
  by_cases hn : n = 0
  · subst n
    simp only [term_zero]
    exact continuousOn_const
  · have h : (n:ℂ) ≠ 0 := by exact_mod_cast hn
    simp only [term_of_ne_zero hn]
    exact (continuous_const.div (continuous_id.const_cpow (Or.inl h))
      (fun _ => cpow_ne_zero_iff.mpr (Or.inl h))).continuousOn

def correction (s : ℂ) := LFunctionResidueClassAux a s - L ↗powers s

theorem correction_continuous : ContinuousOn correction {s : ℂ | 1 ≤ s.re} :=
  (continuousOn_LFunctionResidueClassAux a).sub powers_continuous

theorem series_eq (σ t : ℝ) (hσ : 0 < σ) :
    L ↗primes (line σ t) =
      correction (line σ t) + (2:ℂ)⁻¹ * ((σ:ℂ) + freq t)⁻¹ := by
  have hs : 1 < (line σ t).re := by simpa
  have ha : IsUnit a := by
    exact ⟨⟨a,a,by decide,by decide⟩,rfl⟩
  rw [residue_eq,LSeries_sub (residue_sum _ hs) (powers_sum _ hs.le),correction,
    eqOn_LFunctionResidueClassAux ha (show line σ t ∈ {s : ℂ | 1 < s.re} from hs),
    show Nat.totient 4 = 2 by decide, Nat.cast_ofNat]
  dsimp only
  rw [show line σ t - 1 = (σ:ℂ) + freq t by unfold line; ring, div_eq_mul_inv]
  ring

private lemma phase_cpow {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    ((n:ℂ) ^ freq t)⁻¹ = phase t (Real.log n) := by
  have h : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  rw [cpow_def_of_ne_zero h,← exp_neg, phase,ofReal_log (Nat.cast_nonneg _),ofReal_natCast]
  congr 1
  ring

lemma term_factor (n : ℕ) (σ t : ℝ) :
    LSeries.term ↗primes (line σ t) n =
      ↑(primes n / (n:ℝ)^(1+σ)) * phase t (Real.log n) := by
  by_cases hn : n = 0
  · subst n
    simp [primes]
  · have h : (n:ℂ) ≠ 0 := by exact_mod_cast hn
    rw [term_of_ne_zero hn,line,cpow_add _ _ h,ofReal_div,ofReal_cpow (Nat.cast_nonneg _),
      ofReal_add,ofReal_one,ofReal_natCast, ← phase_cpow hn]
    ring

theorem coeff_sum {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun n : ℕ => primes n / (n:ℝ)^(1+σ)) := by
  have hs := (primes_sum (line σ 0) (by simpa)).norm
  refine hs.congr fun n => ?_
  simp only [term_factor,norm_mul,norm_phase,mul_one,norm_real,Real.norm_eq_abs]
  exact abs_of_nonneg (div_nonneg (primes_nonneg _) (by positivity))

end SC.Primes
