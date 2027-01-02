import GraphSphericity.Spectral.Moments

/-! # Consequences of the cubic trace

The tangent at the mean rules out dimensions one through five. For the
individual bound we use a second tangent at `1 + 5p/2`. The resulting
gap at `7/4` is a polynomial with positive coefficients.
-/

noncomputable section
namespace GS.Spectral
open GS.Odd Finset

variable {ι : Type} {d : ℕ} {p t w : ℝ} {B : Finset ι} {u : ι → ℝ}

def gap (w z : ℝ) := (z-w)^2 * (z+2*w)

def budget (d : ℕ) (t w : ℝ) := (d:ℝ) + t^3 - 3*w^2*(d+t) + 2*d*w^3

lemma gap_nonneg (hw : 1 ≤ w) {z : ℝ} (hz : -1 ≤ z) : 0 ≤ gap w z :=
  mul_nonneg (sq_nonneg _) (by linarith)

theorem Moments.gaps (h : Moments d p t B u) :
    ∑ i ∈ B, gap w (u i) ≤ budget d t w := by
  have he (z : ℝ) : gap w z = z^3 - 3*w^2*z + 2*w^3 := by unfold gap; ring
  simp only [he,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,
    h.card,h.first,budget]
  linarith only [h.third]

lemma budget_mono {a b w : ℝ} (ha : w ≤ a) (hab : a ≤ b) (hw : 0 ≤ w) :
    budget d a w ≤ budget d b w := by
  have h₀ : 0 ≤ a := hw.trans ha
  unfold budget
  linarith only [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ a^2+a*b+b^2-3*w^2 by
    nlinarith [pow_le_pow_left₀ hw ha 2,pow_le_pow_left₀ h₀ hab 2,
      mul_le_mul_of_nonneg_left hab h₀])]

lemma gap_mono {a b w : ℝ} (ha : w ≤ a) (hab : a ≤ b) (hw : 0 ≤ w) :
    gap w a ≤ gap w b := by
  unfold gap
  gcongr
  linarith

/-- The shifted mean is `1 + t/d = 1 + 2*p*t`. -/
theorem Moments.quadratic (h : Moments d p t B u) (hp : 0 < p) (hd : 2*p*d = 1) :
    0 ≤ (1-4*p^2)*t^2 - 6*p*t - 3 := by
  let m := 1+2*p*t
  have ht : 0 < t := by linarith [h.lower]
  have hm : 1 ≤ m := le_add_of_nonneg_right (by positivity)
  have hb : 0 ≤ budget d t m :=
    (sum_nonneg fun i hi => gap_nonneg hm (h.range i hi).1).trans h.gaps
  have he : budget d t m = t * ((1-4*p^2)*t^2 - 6*p*t - 3) := by
    unfold budget m
    linear_combination (2*p*t^2*(2*(1+2*p*t)+1)) * hd
  rw [he] at hb
  exact nonneg_of_mul_nonneg_right hb ht

theorem Moments.dimension (h : Moments d (param d) t B u) (hd : 1 ≤ d) :
    6 ≤ d ∧ param d ≤ 1/12 := by
  have hp := param_pos hd
  have he := param_eq hd
  have hp' : param d ≤ 1/2 := by
    have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd
    linarith only [he,mul_le_mul_of_nonneg_left h1 hp.le]
  have h6 : 6 ≤ d := by
    by_contra! h5
    have h₅ : (d:ℝ) ≤ 5 := by exact_mod_cast (show d ≤ 5 by omega)
    have h₁ : 1/10 ≤ param d := by
      linarith only [he,mul_le_mul_of_nonneg_left h₅ hp.le]
    have hu : t ≤ 2 + param d := h.upper
    have ht := h.lower
    have h₂ : 4 ≤ t^2 := by nlinarith
    have h₃ : 0 ≤ 2 + param d + t - 6*param d := by linarith
    linarith only [h.quadratic hp he,mul_nonneg (sub_nonneg.mpr hu) h₃,
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg (param d)),
      h₁,pow_le_pow_left₀ (by norm_num) h₁ 2]
  have h₆ : (6:ℝ) ≤ d := by exact_mod_cast h6
  exact ⟨h6,by linarith only [he,mul_le_mul_of_nonneg_left h₆ hp.le]⟩

private lemma gap_strict (hp : 0 < p) (hd : 2*p*d = 1) :
    budget d (L p) (1+5*p/2) < gap (1+5*p/2) (7/4) := by
  have he : gap (1+5*p/2) (7/4) - budget d (L p) (1+5*p/2) =
      7/64 + 3*p/8 + 569*p^2/16 + 49*p^3 := by
    unfold gap budget L
    linear_combination -(25/8*p*(2*(1+5*p/2)+1)) * hd
  exact sub_pos.mp (he.symm ▸ (by positivity : 0 < 7/64 + 3*p/8 + 569*p^2/16 + 49*p^3))

theorem Moments.seven_quarters (h : Moments d p t B u)
    (hp : 0 < p) (hp' : p ≤ 1/12) (hd : 2*p*d = 1) (i : ι) (hi : i ∈ B) :
    u i < 7/4 := by
  let w := 1+5*p/2
  have hw : 1 ≤ w := le_add_of_nonneg_right (by positivity)
  have hw' : w ≤ 7/4 := by unfold w; linarith
  have ht : w ≤ t := by linarith [h.lower]
  have hle : gap w (u i) ≤ ∑ j ∈ B, gap w (u j) :=
    single_le_sum (f := fun j => gap w (u j)) (fun j hj => gap_nonneg hw (h.range j hj).1) hi
  have hlt := (hle.trans h.gaps).trans_lt
    ((budget_mono ht h.upper (by linarith)).trans_lt (gap_strict hp hd))
  exact lt_of_not_ge fun hge => hlt.not_ge (gap_mono hw' hge (by linarith))

end GS.Spectral
