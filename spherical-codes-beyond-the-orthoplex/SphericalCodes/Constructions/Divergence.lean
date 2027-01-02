import Mathlib

/-!
# Reciprocal primes in the class 1 modulo 4

The restricted von Mangoldt series has a pole at one. After multiplication
by x - 1, its prime terms are bounded by 1/p, its remaining terms have
a summable majorant, and every term tends to zero. Dominated convergence
therefore precludes a finite sum of the prime reciprocals.
-/

noncomputable section
namespace SC.Constructions
open ArithmeticFunction ArithmeticFunction.vonMangoldt Filter
open scoped Topology

private def primeTerm (n : ℕ) : ℝ :=
  if n.Prime ∧ (n : ZMod 4) = 1 then 1 / (n : ℝ) else 0

private def otherTerm (n : ℕ) : ℝ :=
  (if n.Prime then 0 else residueClass (1 : ZMod 4) n) / n

private def scaledTerm (x : ℝ) (n : ℕ) :=
  (x - 1) * (residueClass (1 : ZMod 4) n / (n : ℝ) ^ x)

private lemma scaled_bound {x : ℝ} (hx : x ∈ Set.Ioc 1 2) (n : ℕ) :
    ‖scaledTerm x n‖ ≤ primeTerm n + otherTerm n := by
  have hpos := sub_pos.mpr hx.1
  have hn := residueClass_nonneg (1 : ZMod 4) n
  unfold scaledTerm primeTerm otherTerm
  rw [Real.norm_of_nonneg (by positivity)]
  rcases n.eq_zero_or_pos with rfl | hp
  · simp
  have hp' : 0 < (n : ℝ) := by exact_mod_cast hp
  by_cases hprime : n.Prime
  · rw [if_pos hprime, zero_div, add_zero]
    by_cases hm : (n : ZMod 4) = 1
    · rw [if_pos ⟨hprime, hm⟩, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hp', one_mul]
      have hlog := (le_div_iff₀' hpos).mp (Real.log_le_rpow_div hp'.le hpos)
      calc
        _ ≤ (n : ℝ) ^ (x - 1) * n := by
          apply mul_le_mul_of_nonneg_right _ hp'.le
          exact (mul_le_mul_of_nonneg_left
            ((residueClass_le (1 : ZMod 4) n).trans vonMangoldt_le_log) hpos.le).trans hlog
        _ = _ := by
          rw [← Real.rpow_add_one hp'.ne', sub_add_cancel]
    · simp [residueClass, hm, Set.indicator]
  · rw [if_neg (fun h ↦ hprime h.1), if_neg hprime, zero_add]
    calc
      _ ≤ 1 * (residueClass (1 : ZMod 4) n / (n : ℝ) ^ x) :=
        mul_le_mul_of_nonneg_right (by linarith [hx.2]) (by positivity)
      _ ≤ _ := by
        rw [one_mul]
        apply div_le_div_of_nonneg_left hn hp'
        conv_lhs => rw [← Real.rpow_one (n : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp) hx.1.le

private lemma scaled_tends_zero (n : ℕ) :
    Tendsto (fun x ↦ scaledTerm x n) (𝓝[>] (1:ℝ)) (𝓝 0) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [scaledTerm]
  have hc : Continuous (fun x ↦ scaledTerm x n) := by
    unfold scaledTerm
    have hp : 0 < (n : ℝ) := by exact_mod_cast hn
    exact (continuous_id.sub continuous_const).mul
      (continuous_const.div (Real.continuous_const_rpow hp.ne') (fun _ ↦ (Real.rpow_pos_of_pos hp _).ne'))
  simpa [scaledTerm] using hc.continuousWithinAt
    (x := 1) (s := Set.Ioi 1) |>.tendsto

private theorem reciprocal_divergence : ¬ Summable primeTerm := by
  intro h
  have ho : Summable otherTerm := summable_residueClass_non_primes_div (1 : ZMod 4)
  have hlim : Tendsto (fun x ↦ ∑' n, scaledTerm x n) (𝓝[>] (1:ℝ)) (𝓝 0) := by
    have hs := tendsto_tsum_of_dominated_convergence (f := scaledTerm) (g := fun _ ↦ 0)
      (h.add ho) scaled_tends_zero (by
        filter_upwards [Ioc_mem_nhdsGT one_lt_two] with x hx
        exact scaled_bound hx)
    simpa using hs
  obtain ⟨C, hC⟩ := LSeries_residueClass_lower_bound (isUnit_one : IsUnit (1 : ZMod 4))
  let r : ℝ := ((Nat.totient 4 : ℕ) : ℝ)⁻¹
  have hr : 0 < r := inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr (by norm_num : 0 < 4))
  have hl : Tendsto (fun x ↦ r - (x-1)*C) (𝓝[>] (1:ℝ)) (𝓝 r) := by
    simpa using (show Continuous (fun x : ℝ ↦ r - (x-1)*C) by fun_prop).continuousWithinAt
      (x := 1) (s := Set.Ioi 1) |>.tendsto
  refine hr.not_ge (le_of_tendsto_of_tendsto hl hlim ?_)
  filter_upwards [Ioc_mem_nhdsGT one_lt_two] with x hx
  have hlow := mul_le_mul_of_nonneg_left (hC hx) (sub_pos.mpr hx.1).le
  rw [mul_sub, mul_div_cancel₀ _ (sub_pos.mpr hx.1).ne'] at hlow
  simpa only [scaledTerm, tsum_mul_left] using hlow

/-- Choose a finite set of sufficiently large primes with arbitrarily
large sum of reciprocals. The lower cutoff removes divisors of a modulus. -/
theorem large_prime_sum (b : ℕ) (A : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p % 4 = 1 ∧ b < p) ∧
      A < ∑ p ∈ S, 1 / (p : ℝ) := by
  by_contra! h
  apply reciprocal_divergence
  apply summable_of_sum_le (c := (∑ p ∈ Finset.range (b+1), primeTerm p) + A)
  · intro n
    simp only [Pi.zero_apply, primeTerm]
    split <;> positivity
  intro T
  let V := T.filter (fun p ↦ ¬p ≤ b)
  let S := V.filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod 4) = 1)
  have hs : ∀ p ∈ S, p.Prime ∧ p % 4 = 1 ∧ b < p := by
    intro p hp
    obtain ⟨hpv, hprime, hm⟩ := Finset.mem_filter.mp hp
    have hmod := congrArg ZMod.val hm
    rw [ZMod.val_natCast] at hmod
    exact ⟨hprime, hmod, lt_of_not_ge (Finset.mem_filter.mp hpv).2⟩
  rw [← Finset.sum_filter_add_sum_filter_not T (fun p ↦ p ≤ b)]
  apply add_le_add
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ ↦ ?_)
    · intro i hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2)
    · unfold primeTerm
      split <;> positivity
  · simpa only [S, V, Finset.sum_filter, primeTerm] using h S hs

end SC.Constructions
