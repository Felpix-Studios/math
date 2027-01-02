import GraphSphericity.Loss.Scalar

/-! # Polynomial comparisons for the baseline and the three endpoints -/
noncomputable section
namespace GS.Loss
open GS.Odd
variable {p : ℝ} {d : ℕ}

lemma baseline (hp : 0 < p) (hdp : 2*(d:ℝ)*p = 1) :
    E d p - (2*(d:ℝ)+1)*f p ≤ T p := by
  have hd : (d:ℝ) = 1/(2*p) := by
    rw [eq_div_iff (by positivity)]
    linarith only [hdp]
  have he : T p - E d p + (2*(d:ℝ)+1)*f p =
      149.5*p^3 + 432*p^4 + 564*p^5 + 276*p^6 + 48*p^7 := by
    unfold E F v α L T f φ₁ A ν C
    rw [hd]
    field_simp
    ring
  linarith only [he,pow_nonneg hp.le 3,pow_nonneg hp.le 4,pow_nonneg hp.le 5,
    pow_nonneg hp.le 6,pow_nonneg hp.le 7]

/-- Every unmatched row costs an extra D. -/
lemma unmatched (hp : 0 < p) (h12 : p ≤ 1/12) : f p + D p ≤ φ₀ p (b p ^ 2) := by
  unfold f D φ₀ φ₁ A ν C b
  linarith only [hp,sq_nonneg p,pow_nonneg hp.le 4,mul_le_mul_of_nonneg_right h12 (sq_nonneg p)]

def e (p : ℝ) := 4/5 + 2*p

/-- Multiplying the desired estimate by the positive pair entry removes its denominator. -/
def gap (p x : ℝ) := x * (φ₀ p (x^2) - f p) - H p * (C p - x)

lemma gap_b (hp : 0 < p) (h12 : p ≤ 1/12) : 0 ≤ gap p (b p) := by
  have hu : 0 ≤ b p * D p - H p * (C p - b p) := by
    have hq := quadratic_pos (a := 8) (b := -0.211) (c := 0.0024)
      (by norm_num) (by norm_num) p
    unfold b H C D
    linarith only [hq,hp,sq_nonneg p,pow_nonneg hp.le 3]
  unfold gap
  linarith only [hu,mul_le_mul_of_nonneg_left (unmatched hp h12) (b_pos hp).le]

lemma gap_e (hp : 0 < p) (h12 : p ≤ 1/12) : 0 ≤ gap p (e p) := by
  have hq := quadratic_pos (a := 5) (b := -0.57) (c := 0.022)
    (by norm_num) (by norm_num) p
  unfold gap f φ₀ φ₁ A ν H C e
  linarith only [hq,hp,sq_nonneg p,pow_nonneg hp.le 4,pow_nonneg hp.le 5,
    mul_le_mul_of_nonneg_right h12 (sq_nonneg p)]

lemma ratio_e (hp : 0 < p) :
    H p ≤ e p * (C p + e p) * (3*(C p ^ 2 + e p ^ 2) - A p) := by
  have hq := quadratic_pos (a := 39.2) (b := -3.32) (c := 0.1998)
    (by norm_num) (by norm_num) p
  unfold H e C A ν
  linarith only [hq,pow_nonneg hp.le 3,pow_nonneg hp.le 4]

end GS.Loss
