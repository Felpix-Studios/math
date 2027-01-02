import SphericalCodes.Spectral.Spectrum

/-! # Second moment on an unpaired block -/

noncomputable section
namespace SC.Spectral
open Matrix Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An entry bound and a bound on the squared operator norm control the average
row mass. Linearize the square at the desired average to include the empty case. -/
theorem row_mass {Q : Matrix ι ι ℝ} (hQ : Q.IsHermitian) (h : ∀ i j, 0 ≤ Q i j)
    {r w a : ℝ} (hr : ∀ i j, Q i j ^ 2 ≤ r) (hw : ∀ i, hQ.eigenvalues i ^ 2 ≤ w)
    (ha : 0 < a) (haw : w + r ≤ 2 * a) :
    (Q * Q).trace ≤ a * Fintype.card ι := by
  have hrow := (row_max hQ (fun _ => r) hr).trans (collision hQ h)
  have h4 : frobSq (Q * Q) ≤ w * (Q * Q).trace := by
    rw [frobSq_sq hQ, trace_sq hQ, mul_sum]
    refine sum_le_sum fun i _ => ?_
    nlinarith only [mul_le_mul_of_nonneg_right (hw i) (sq_nonneg (hQ.eigenvalues i))]
  have hlin := sum_le_sum (s := univ) fun i _ =>
    show (2 * a + r) * (Q * Q) i i - 2 * a ^ 2 + w * (Q * Q) i i ≤
      (Q * Q) i i * ((Q * Q) i i - r) + (Q * Q) i i ^ 2 + r * (Q * Q) i i by
        nlinarith only [sq_nonneg ((Q * Q) i i - a),
          mul_le_mul_of_nonneg_right haw (sq_diag_nn hQ i)]
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ,
    ← Finset.mul_sum] at hlin
  rw [trace_sum] at h4 ⊢
  apply le_of_mul_le_mul_left _ ha
  linarith only [hlin, h4, hrow]

theorem unpaired_trace (G : Matrix ι ι ℝ) (s : ℝ) (hpos : G.PosSemidef)
    (hdiag : ∀ i, G i i = 1) (hceil : ∀ i j, i ≠ j → G i j ≤ s)
    (hsmall : ∀ i j, i ≠ j → -(0.75 : ℝ) ≤ G i j) (hsize : Fintype.card ι ≤ 340)
    (hs : 0 < s) (hs' : s ≤ 0.000001) :
    trace (G * G) ≤ (1.79 : ℝ) * Fintype.card ι := by
  have ht : s < 1 := by linarith
  have hsize' : (Fintype.card ι : ℝ) ≤ 340 := by exact_mod_cast hsize
  have hp : s / (1 - s) ≤ 0.0000011 := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - s)]
    linarith
  have hn := shift_nonneg ht hdiag hceil
  have hr (i j : ι) : shift s G i j ^ 2 ≤ (0.751 : ℝ) ^ 2 := by
    apply pow_le_pow_left₀ (hn i j)
    by_cases hij : i = j
    · subst j
      rw [shift_diag ht hdiag]
      norm_num
    rw [shift_offdiag s G hij, div_le_iff₀ (sub_pos.mpr ht)]
    linarith [hsmall _ _ hij]
  have hw (i : ι) : (shift_h s G hpos).eigenvalues i ^ 2 ≤ 1.001 := by
    have h := shift_abs_bound hs ht hpos hdiag hceil i
    have he : |(shift_h s G hpos).eigenvalues i| ≤ 1.0004 := by
      linarith only [h, hsize', mul_le_mul_of_nonneg_left hp
        (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) he _).trans (by norm_num)
  have hq := row_mass (shift_h s G hpos) hn hr hw
    (show (0 : ℝ) < 0.783 by norm_num) (by norm_num)
  have hg (i j : ι) : G i j ^ 2 ≤ (if i = j then 1 else 0) + s ^ 2 + shift s G i j ^ 2 := by
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl, hdiag]
      nlinarith
    rw [if_neg hij]
    have he : s - G i j ≤ shift s G i j := by
      rw [shift_offdiag s G hij, le_div_iff₀ (sub_pos.mpr ht)]
      nlinarith [hceil _ _ hij]
    nlinarith only [pow_le_pow_left₀ (sub_nonneg.mpr (hceil _ _ hij)) he 2,
      mul_nonneg hs.le (sub_nonneg.mpr (hceil _ _ hij))]
  have hmass := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => hg i j
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, sum_ite_eq, mem_univ,
    ite_true, mul_one] at hmass
  rw [trace_mul_self (shift_h s G hpos)] at hq
  rw [trace_mul_self hpos.isHermitian]
  unfold frobSq at hq ⊢
  have hsmall' : (Fintype.card ι : ℝ) * s ^ 2 ≤ 0.007 := by
    exact (mul_le_mul hsize' (pow_le_pow_left₀ hs.le hs' _) (sq_nonneg _) (by norm_num)).trans
      (by norm_num)
  linarith only [hmass, hq, mul_le_mul_of_nonneg_left hsmall'
    (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]

end SC.Spectral
