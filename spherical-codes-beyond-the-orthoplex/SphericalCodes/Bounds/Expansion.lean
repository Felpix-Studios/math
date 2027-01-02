import SphericalCodes.Constructions.AllOrders
import SphericalCodes.Rigidity.Theorems

/-! # Three terms for the optimum with two extra points -/

noncomputable section
namespace SC
open EndStatement Filter Asymptotics

/-- The all-orders estimate with the sharp lower bound supplied. -/
theorem two_extra_gap :
    (fun d : ℕ => ρ d (2*d+2) - 1 / ((d:ℝ)+2)) =O[atTop]
      (fun d => 1 / (d:ℝ)^((7:ℝ)/2)) :=
  Constructions.all_orders_no_log Rigidity.twoExtraLower

/-- Expanding the rational lower bound costs only a term of order d⁻⁴. -/
theorem expansion_no_log :
    (fun d : ℕ => ρ d (2*d+2) - (1/(d:ℝ) - 2/(d:ℝ)^2 + 4/(d:ℝ)^3)) =O[atTop]
      (fun d => 1 / (d:ℝ)^((7:ℝ)/2)) := by
  refine two_extra_gap.triangle (IsBigO.of_bound 8 ?_)
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := zero_lt_one.trans_le hd'
  have he : 1 / ((d:ℝ)+2) - (1/(d:ℝ) - 2/(d:ℝ)^2 + 4/(d:ℝ)^3) =
      -(8 / ((d:ℝ)^3 * ((d:ℝ)+2))) := by field_simp; ring
  rw [he,norm_neg,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    ← mul_div_assoc,mul_one]
  refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
  calc
    (d:ℝ)^((7:ℝ)/2) ≤ (d:ℝ)^4 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hd' (by norm_num)
    _ ≤ (d:ℝ)^3 * ((d:ℝ)+2) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The expansion in the introduction, with its stated logarithmic factor. -/
theorem expansion :
    (fun d : ℕ => ρ d (2*d+2) - (1/(d:ℝ) - 2/(d:ℝ)^2 + 4/(d:ℝ)^3)) =O[atTop]
      (fun d => Real.sqrt (Real.log d) / (d:ℝ)^((7:ℝ)/2)) := by
  refine expansion_no_log.trans (IsBigO.of_bound 1 ?_)
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually (eventually_ge_atTop 1)] with d hd
  rw [one_mul,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (Real.one_le_sqrt.mpr hd) (by positivity)

end SC
