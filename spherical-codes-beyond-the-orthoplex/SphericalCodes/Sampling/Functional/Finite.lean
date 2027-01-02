import SphericalCodes.Sampling.Defs

/-! # Operator norm and entry estimates for finite samples -/

noncomputable section
namespace SC.Sampling
open Kernel
open scoped RealInnerProductSpace Matrix

variable {n : ℕ}

theorem sample_symm {d : ℝ → ℝ → ℝ} (hd : ∀ u v, d u v = d v u) (x : Fin n → ℝ) :
    (sample d x).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  simp [sample, hd (x j) (x i), eq_comm]

private def row (B : Mat n) (i : Fin n) : E n := WithLp.toLp 2 (B i)

private theorem row_eval (B : Mat n) (v : E n) (i : Fin n) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) B v) i = ⟪v, row B i⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rfl

private theorem row_sq {a : ℝ → ℝ → ℝ} {A : ℝ} (hA : ∀ u v, |a u v| ≤ A)
    (x : Fin n → ℝ) (i : Fin n) :
    (n : ℝ) * ‖row (sample a x) i‖ ^ 2 ≤ A ^ 2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  rw [EuclideanSpace.real_norm_sq_eq]
  apply le_of_mul_le_mul_left _ hn
  rw [← mul_assoc, ← sq, Finset.mul_sum]
  refine (Finset.sum_le_sum (g := fun _ => A ^ 2) fun j _ => ?_).trans_eq (by simp)
  change (n : ℝ) ^ 2 * (sample a x i j) ^ 2 ≤ _
  rw [← mul_pow]
  by_cases hij : i = j
  · simp [sample, hij, sq_nonneg]
  simp only [sample, Matrix.of_apply, if_neg hij, mul_div_cancel₀ _ hn.ne']
  exact (sq_le_sq.mpr ((hA _ _).trans (le_abs_self _)))

theorem sample_norm {d : ℝ → ℝ → ℝ} {M : ℝ} (hM : ∀ u v, |d u v| ≤ M)
    (x : Fin n → ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (sample d x)‖ ≤ M := by
  have hp : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  refine ContinuousLinearMap.opNorm_le_bound _ hp fun v => ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow]
  by_cases h0 : n = 0
  · subst n
    simp [mul_nonneg, sq_nonneg]
  have hn : (0 : ℝ) < n := by positivity
  apply le_of_mul_le_mul_left _ hn
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (g := fun _ => M ^ 2 * ‖v‖ ^ 2) fun i _ => ?_).trans_eq (by simp)
  rw [row_eval]
  refine (mul_le_mul_of_nonneg_left
    (sq_le_sq.mpr ((abs_real_inner_le_norm v _).trans (le_abs_self _))) hn.le).trans ?_
  rw [mul_pow, mul_comm (‖v‖ ^ 2), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (row_sq hM x i) (sq_nonneg _)

theorem sandwich_le {a : ℝ → ℝ → ℝ} {A : ℝ} (hA : ∀ u v, |a u v| ≤ A)
    (x : Fin n → ℝ) (T : Mat n) (i j : Fin n) :
    |(n : ℝ) * (sample a x * T * (sample a x)ᵀ) i j| ≤
      A ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) T‖ := by
  let B := sample a x
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) T
  have he : (B * T * Bᵀ) i j = ⟪L (row B j), row B i⟫ := by
    rw [Matrix.mul_assoc, ← row_eval]
    rfl
  have hr : (n : ℝ) * ‖row B j‖ * ‖row B i‖ ≤ A ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (two_mul_le_add_sq ‖row B j‖ ‖row B i‖)
      (Nat.cast_nonneg (α := ℝ) n)
    linarith only [h, row_sq hA x i, row_sq hA x j]
  change |(n : ℝ) * (B * T * Bᵀ) i j| ≤ A ^ 2 * ‖L‖
  rw [he, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  calc
    _ ≤ (n : ℝ) * (‖L‖ * ‖row B j‖ * ‖row B i‖) :=
      mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (L.le_opNorm _) (norm_nonneg _))) (Nat.cast_nonneg _)
    _ = ((n : ℝ) * ‖row B j‖ * ‖row B i‖) * ‖L‖ := by ring
    _ ≤ A ^ 2 * ‖L‖ := mul_le_mul_of_nonneg_right hr (norm_nonneg _)

end SC.Sampling
