import Mathlib

/-! # Comparing path fluctuations and errors with the prescribed cubic change -/

noncomputable section
namespace SC.Path
open Filter Asymptotics

def fluct (m : ℕ) : ℝ := Real.sqrt m * Real.sqrt (Real.log m)

def error (m : ℕ) : ℝ := 10^11 * (m : ℝ) * Real.log m

private lemma power_split (m : ℕ) :
    (m : ℝ)^((11 : ℝ)/10) = (m : ℝ) * (m : ℝ)^((1 : ℝ)/10) := by
  rw [show (11 : ℝ)/10 = 1 + 1/10 by norm_num,
    Real.rpow_add_of_nonneg (Nat.cast_nonneg _) (by norm_num) (by norm_num), Real.rpow_one]

private lemma log_small : (fun m : ℕ => Real.log m) =o[atTop]
    (fun m : ℕ => (m : ℝ)^((1 : ℝ)/10)) :=
  (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/10)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))

lemma error_small : error =o[atTop] (fun m : ℕ => (m : ℝ)^((11 : ℝ)/10)) := by
  have h := (isBigO_refl (fun m : ℕ => (m : ℝ)) atTop).mul_isLittleO log_small
  exact (h.const_mul_left (10^11)).congr (fun m => (mul_assoc ..).symm)
    (fun m => (power_split m).symm)

lemma scales : ∀ᶠ m : ℕ in atTop, 1 ≤ Real.log m ∧
    fluct m ≤ (m : ℝ)^((7 : ℝ)/10) ∧
    10^15 * (10^5 * Real.sqrt (Real.log m))^2 ≤ Real.sqrt m ∧
    error m + 1000 * (10^5 * Real.sqrt (Real.log m))^2 * (Real.sqrt m)^2 ≤
      (m : ℝ)^((11 : ℝ)/10) / 4 := by
  have hm := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hm.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp hm).eventually (eventually_ge_atTop 1),
    (log_small.const_mul_left (10^25)).eventuallyLE] with m hm' hl hb
  change 1 ≤ (m : ℝ) at hm'
  change 1 ≤ Real.log m at hl
  have hlog : 0 ≤ Real.log m := zero_le_one.trans hl
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)] at hb
  refine ⟨hl, ?_, ?_, ?_⟩
  · have hs : Real.sqrt (Real.log m) ≤ Real.log m :=
      Real.sqrt_le_iff.mpr ⟨hlog, by nlinarith⟩
    rw [fluct, Real.sqrt_eq_rpow (m : ℝ)]
    refine (mul_le_mul_of_nonneg_left (hs.trans (show Real.log m ≤ (m : ℝ)^((1 : ℝ)/10)
      by linarith)) (by positivity : 0 ≤ (m : ℝ)^((1 : ℝ)/2))).trans ?_
    rw [← Real.rpow_add (by linarith : 0 < (m : ℝ))]
    exact Real.rpow_le_rpow_of_exponent_le hm' (by norm_num)
  · rw [mul_pow, Real.sq_sqrt hlog, Real.sqrt_eq_rpow]
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hm'
      (by norm_num : (1 : ℝ)/10 ≤ 1/2))
    linarith
  · rw [error, mul_pow, Real.sq_sqrt hlog, Real.sq_sqrt (Nat.cast_nonneg _), power_split]
    linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg m),
      mul_nonneg (Nat.cast_nonneg m) hlog]

end SC.Path
