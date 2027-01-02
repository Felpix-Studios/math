import SphericalCodes.Primes.Test
import SphericalCodes.Primes.Transform

/-!
# Primes congruent to three modulo four in short multiplicative intervals

The test is eventually positive. All prime terms outside a specified
interval are nonpositive, so a prime in that class lies inside it.
-/

noncomputable section
open MeasureTheory FourierTransform Complex Filter
open scoped Real Topology
namespace SC

private lemma Primes.logarithmic {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ |Real.log p - x| < δ := by
  obtain ⟨F,hc,hs,hi,hp,hδ'⟩ := test_exists δ hδ
  filter_upwards [positive hc hs hi hp] with x hx
  obtain ⟨σ,hσ,hpos⟩ := hx
  by_contra hn
  refine hpos.not_ge (HasSum.nonpos (fun n => ?_) (tested_sum hc hs x hσ))
  by_cases he : primes n = 0
  · simp [he]
  obtain ⟨hpr,hmod⟩ := primes_support n he
  apply mul_nonpos_of_nonneg_of_nonpos (div_nonneg (primes_nonneg _) (by positivity))
  exact hδ' _ (le_of_not_gt (fun ht => hn ⟨n,hpr,hmod,ht⟩))

/-- The prime supply needed for both constructions of Section 11.
The relative width can be made arbitrarily small. -/
theorem prime_supply (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ x ≤ (p:ℝ) ∧
      (p:ℝ) ≤ (1+ε)*x := by
  let δ := Real.log (1+ε) / 2
  have hδ : 0 < δ := half_pos (Real.log_pos (by linarith))
  have ht : Tendsto (fun x : ℝ => Real.log x + δ) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right hδ.le) Real.tendsto_log_atTop
  filter_upwards [ht.eventually (Primes.logarithmic hδ),eventually_gt_atTop 0] with x hp hx
  obtain ⟨p,hp,hm,hi⟩ := hp
  obtain ⟨hl,hu⟩ := abs_lt.mp hi
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  refine ⟨p,hp,hm,(Real.log_le_log_iff hx hp').mp (by linarith),?_⟩
  rw [← Real.log_le_log_iff hp' (by positivity), Real.log_mul (by positivity) hx.ne']
  unfold δ at hu
  linarith

end SC
