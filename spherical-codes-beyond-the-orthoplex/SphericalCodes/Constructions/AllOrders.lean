import SphericalCodes.Constructions.Endpoints

/-!
# The all-orders error term

The balanced interval construction removes the logarithmic factor in
Appendix A. The statement from the paper follows by comparison.
-/

noncomputable section
namespace SC.Constructions
open EndStatement Filter Asymptotics

theorem upper_no_log {d : ℕ} (hd : 10^120 ≤ Real.sqrt ((d:ℝ)+1)) :
    ρ d (2*d+2) - 1 / ((d:ℝ)+2) ≤ 10^47 / ((d:ℝ)+1)^((7:ℝ)/2) := by
  have h : Scale (ZMod (d+1)) (Real.sqrt ((d:ℝ)+1)) := by
    exact ⟨by simp [ZMod.card, Real.sq_sqrt (by positivity : 0 ≤ (d:ℝ)+1)], hd⟩
  have he : Real.sqrt ((d:ℝ)+1)^7 = ((d:ℝ)+1)^((7:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]
    congr 1
    norm_num
  simpa only [he] using quantitative_upper h

theorem all_orders_no_log (lower : TwoExtraLower) :
    (fun d : ℕ ↦ ρ d (2*d+2) - 1 / ((d:ℝ)+2)) =O[atTop]
      (fun d : ℕ ↦ 1 / (d:ℝ)^((7:ℝ)/2)) := by
  refine IsBigO.of_bound (10^47) ?_
  have h := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually (eventually_ge_atTop (10^120)), eventually_ge_atTop (10^6)]
    with d hd hd'
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hs : 10^120 ≤ Real.sqrt ((d:ℝ)+1) := le_trans hd (Real.sqrt_le_sqrt (by simp))
  simp only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (lower d hd')),
    abs_of_nonneg (by positivity : 0 ≤ 1 / (d:ℝ)^((7:ℝ)/2))]
  rw [← mul_div_assoc, mul_one]
  exact (upper_no_log hs).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Real.rpow_le_rpow hp.le (by simp) (by norm_num)))

theorem all_orders (lower : TwoExtraLower) : AllOrders := by
  refine (all_orders_no_log lower).trans (IsBigO.of_bound 1 ?_)
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually (eventually_ge_atTop 1)] with d hd
  simp only [Real.norm_eq_abs, one_mul]
  rw [abs_of_nonneg (by positivity : 0 ≤ 1 / (d:ℝ)^((7:ℝ)/2)),
    abs_of_nonneg (by positivity : 0 ≤ Real.sqrt (Real.log d) / (d:ℝ)^((7:ℝ)/2))]
  exact div_le_div_of_nonneg_right (Real.one_le_sqrt.mpr hd) (by positivity)

end SC.Constructions
