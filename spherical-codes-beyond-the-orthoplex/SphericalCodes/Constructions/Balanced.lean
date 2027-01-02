import SphericalCodes.Constructions.Swap

/-!
# Selecting a balanced fixed point
-/

noncomputable section
namespace SC.Constructions

variable {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G] {R : ℝ}

structure Route (G : Type) [Fintype G] [AddCommGroup G] (R : ℝ) where
  last : ℕ
  sign : ℕ → G → ℝ
  regular : ∀ n, SignRow R (sign n)
  step : ∀ n, n < last → Step R (sign n) (sign (n+1))
  positive : 10^25 * R^2 ≤ cubic (sign 0)
  negative : cubic (sign last) ≤ -(10^25 * R^2)

theorem balanced_on_route (s : Scale G R) (r : Route G R) :
    ∃ n ≤ r.last, ∃ h, Fixed R (r.sign n) h ∧ |rowError R (r.sign n) h| ≤ 10^44/R := by
  choose h hh using fun i ↦ fixed_exists (r.regular i) s
  let f (i : ℕ) := rowError R (r.sign i) (h i)
  have hp := s.pos
  have hc : 1 ≤ slope R ^ 2 := one_le_pow₀ s.slope_bounds.1
  have hstart : f 0 ≤ 0 := by
    apply (mul_le_mul_iff_right₀ (show 0 < 2*R^2 by positivity)).mp
    unfold f
    linarith only [(abs_le.mp (endpoint (r.regular 0) s (hh 0))).2,
      mul_le_mul hc r.positive (by positivity) (sq_nonneg _), sq_nonneg R]
  have hend : 0 ≤ f r.last := by
    apply (mul_nonneg_iff_of_pos_left (show 0 < 2*R^2 by positivity)).mp
    unfold f
    have h₁ : 10^25 * R^2 ≤ -cubic (r.sign r.last) := by linarith only [r.negative]
    linarith only [(abs_le.mp (endpoint (r.regular r.last) s (hh r.last))).1,
      mul_le_mul hc h₁ (by positivity) (sq_nonneg _), sq_nonneg R]
  by_contra! hbad
  have hhbad (n : ℕ) (hn : n ≤ r.last) : 10^44/R < |f n| := hbad _ hn _ (hh n)
  have hneg (n : ℕ) (hn : n ≤ r.last) : f n < 0 := by
    induction n with
    | zero =>
      exact lt_of_le_of_ne hstart (abs_pos.mp (lt_trans (by positivity) (hhbad 0 hn)))
    | succ n ih =>
      have hprev := ih (by omega)
      have hb : |f (n+1) - f n| ≤ 10^44/R :=
        (r.step n hn).error_change s (r.regular n) (r.regular (n+1)) (hh n) (hh (n+1))
      by_contra! he
      have hnext := hhbad (n+1) hn
      rw [abs_of_nonneg he] at hnext
      linarith only [hprev, hnext, (abs_le.mp hb).2]
  exact hend.not_gt (hneg _ le_rfl)

theorem balanced_fixed (s : Scale G R) (r : Route G R) :
    ∃ e h : G → ℝ, SignRow R e ∧ Fixed R e h ∧ |rowError R e h| ≤ 10^44/R := by
  obtain ⟨n,_,h,F,hr⟩ := balanced_on_route s r
  exact ⟨r.sign n,h,r.regular n,F,hr⟩

end SC.Constructions
