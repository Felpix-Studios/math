import SphericalCodes.Spectral.Spectrum

/-!
# Odd moments of the exceptional block

For every positive integer N one polynomial controls the error between
the fourth and second moments. Its odd term has nonnegative trace, and
only one eigenvalue needs the coarser bound above one.
-/

noncomputable section
namespace SC.Growth
open Finset Matrix SC.Spectral

private lemma odd_control (N : ℕ) {x : ℝ} (hx : x ≤ 1) :
    N * (x ^ 4 - x ^ 2) + x ^ (2 * N + 3) ≤ (1 : ℝ) := by
  by_cases h : -1 ≤ x
  · have hsq : x ^ 2 ≤ 1 := by nlinarith
    have hp : x ^ (2 * N + 3) ≤ 1 := by
      apply (le_abs_self _).trans
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨h, hx⟩)
    have hsub : x ^ 4 - x ^ 2 ≤ 0 := by nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg x)]
    exact (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos (by positivity) hsub)).trans hp
  have hy : 1 ≤ -x := by linarith
  have h1 := one_add_mul_le_pow (a := x ^ 2 - 1) (by nlinarith) N
  rw [add_sub_cancel] at h1
  have h2 : (x ^ 2) ^ N * x ^ 2 ≤ (x ^ 2) ^ N * -(x ^ 3) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hy (sq_nonneg x)]
  rw [pow_add, pow_mul]
  linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg x), h2, sq_nonneg x]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Q G : Matrix ι ι ℝ}

private lemma moments (N : ℕ) {w : ℝ} (hw : 1 ≤ w)
    (hQ : Q.IsHermitian) (hn : ∀ i j, 0 ≤ Q i j)
    (ht : #{i | 1 < hQ.eigenvalues i} ≤ 1) (hb : ∀ i, |hQ.eigenvalues i| ≤ w) :
    N * (frobSq (Q * Q) - (Q * Q).trace) ≤
      (Fintype.card ι : ℝ) + (N * w ^ 4 + w ^ (2*N+3)) := by
  let C := (N:ℝ) * w ^ 4 + w ^ (2 * N + 3)
  have hw' : 0 ≤ w := by linarith
  have hc : 0 ≤ C := by unfold C; positivity
  have hsum := sum_le_sum (s := univ) fun i _ =>
    show (N:ℝ) * (hQ.eigenvalues i ^ 4 - hQ.eigenvalues i ^ 2) +
        hQ.eigenvalues i ^ (2 * N + 3) ≤ 1 + if 1 < hQ.eigenvalues i then C else 0 by
      split
      · rename_i hi
        have hpos : 0 ≤ hQ.eigenvalues i := by linarith
        have hle := (le_abs_self _).trans (hb i)
        have hf := pow_le_pow_left₀ hpos hle 4
        have hh := pow_le_pow_left₀ hpos hle (2*N+3)
        unfold C
        linarith only [hh, mul_le_mul_of_nonneg_left
          ((sub_le_self _ (sq_nonneg (hQ.eigenvalues i))).trans hf) (Nat.cast_nonneg (α := ℝ) N)]
      · rename_i hi
        rw [add_zero]
        exact odd_control _ (le_of_not_gt hi)
  have htrace : 0 ≤ (Q ^ (2 * N + 3)).trace :=
    sum_nonneg fun i _ => Matrix.pow_apply_nonneg hn _ i i
  have hcount : (∑ i, if 1 < hQ.eigenvalues i then C else 0) ≤ C := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_of_le_one_left hc (by exact_mod_cast ht)
  simp only [sum_add_distrib, ← Finset.mul_sum, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, mul_one] at hsum
  rw [trace_pow hQ] at htrace
  rw [frobSq_sq hQ, trace_sq hQ]
  change _ ≤ _ + C
  linarith only [hsum, htrace, hcount]

variable {s : ℝ}

private lemma compare_shift (hs : 0 < s) (hs' : s < 1)
    (hdiag : ∀ i, G i i = 1) (hceil : ∀ i j, i ≠ j → G i j ≤ s) :
    frobSq G ≤ Fintype.card ι + frobSq (shift s G) + ((Fintype.card ι : ℝ) * s) ^ 2 := by
  have hsum : ∑ i, ∑ j, G i j ^ 2 ≤
      ∑ i, ∑ j, ((if i = j then 1 else 0) + shift s G i j ^ 2 + s ^ 2) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl, hdiag, shift_diag hs' hdiag]
      nlinarith
    · rw [if_neg hij, zero_add, shift_offdiag s G hij]
      have hd : s - G i j ≤ (s - G i j) / (1-s) :=
        le_div_self (sub_nonneg.mpr (hceil i j hij)) (sub_pos.mpr hs') (by linarith)
      nlinarith only [pow_le_pow_left₀ (sub_nonneg.mpr (hceil i j hij)) hd 2,
        mul_nonneg hs.le (sub_nonneg.mpr (hceil i j hij))]
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq, mem_univ,
    ↓reduceIte, mul_one] at hsum
  unfold frobSq
  linarith only [hsum]

/-- Uniform finite exceptional-label bound from Section 9.
Writing b for the block size, the final three terms are small compared
with H when b is O(H), s is O(1/H), and N is chosen sufficiently large. -/
theorem exceptional (N : ℕ) (hN : 0 < N) (hs : 0 < s) (hs' : s < 1)
    (hpos : G.PosSemidef) (hdiag : ∀ i, G i i = 1)
    (hceil : ∀ i j, i ≠ j → G i j ≤ s)
    (e : ι → ℝ) (he0 : ∀ i, 0 ≤ e i) (he : ∀ i j, i ≠ j → e i ≤ 1 + G i j)
    (he' : ∀ i, e i ≤ 1 + s) :
    let b : ℝ := Fintype.card ι
    let p := s / (1-s)
    let w := 1 + b*p
    3 * frobSq G + (∑ i, e i) ≤ 6*b + b*(4*p + 4*p^2) + 3*(b*s)^2 +
      2 * (b + (N*w^4 + w^(2*N+3))) / N := by
  have h := defect hs hs' hpos hdiag hceil e he0 he he'
  rw [frobSq_sub_one] at h
  have h1 := compare_shift hs hs' hdiag hceil
  rw [← trace_mul_self (shift_h s G hpos)] at h1
  have h2 := moments N (w := 1 + Fintype.card ι * (s / (1-s))) (by
      have : 0 ≤ s / (1-s) := div_nonneg hs.le (sub_nonneg.mpr hs'.le)
      exact le_add_of_nonneg_right (by positivity))
    (shift_h s G hpos) (shift_nonneg hs' hdiag hceil) (shift_num_above hs' hpos)
    (shift_abs_bound hs hs' hpos hdiag hceil)
  have h3 := (le_div_iff₀' (by exact_mod_cast hN : 0 < (N:ℝ))).mpr h2
  dsimp
  rw [mul_div_assoc]
  linarith only [h, h1, h3]

end SC.Growth
