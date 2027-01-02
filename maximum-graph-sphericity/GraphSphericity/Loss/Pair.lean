import GraphSphericity.Loss.Endpoints

/-! # The reciprocal loss of a paired row -/
noncomputable section
namespace GS.Loss
open GS.Odd
variable {p c : ℝ}

private def slope (p c : ℝ) :=
  A p - 1 - f p + H p - ((A p)^2 + 6*A p*c^2 + 5*c^4)/8

/-- An explicit supporting tangent for the lower interval. -/
private lemma tangent (hp : 0 < p) (hc : 0 ≤ c) {x : ℝ} (hx : 0 ≤ x) :
    gap p x ≤ gap p c + (x-c)*slope p c := by
  have hA : 0 < A p := by unfold A ν; positivity
  have hu : 0 ≤ (x-c)^2 * (2*A p*(x+2*c) + x^3 + 2*x^2*c + 3*x*c^2 + 4*c^3) := by
    positivity
  unfold gap φ₀ slope
  linarith only [hu]

lemma lower_interval (hp : 0 < p) (h12 : p ≤ 1/12) (hb : b p ≤ c) (he : c ≤ e p) :
    f p + H p * (C p / c - 1) ≤ φ₀ p (c^2) := by
  have hc := (b_pos hp).trans_le hb
  have hg : 0 ≤ gap p c := by
    rcases le_total 0 (slope p c) with hs | hs
    · linarith only [gap_b hp h12,tangent hp hc.le (b_pos hp).le,
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb) hs]
    · have he0 : 0 ≤ e p := by unfold e; positivity
      linarith only [gap_e hp h12,tangent hp hc.le he0,
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr he) hs]
  unfold gap at hg
  field_simp
  linarith only [hg]

lemma upper_interval (hp : 0 < p) (he : e p ≤ c) (hC : c ≤ C p) :
    f p + H p * (C p / c - 1) ≤ φ₁ p (c^2) := by
  have he0 : 0 < e p := by unfold e; positivity
  have hc := he0.trans_le he
  have hC0 := hc.trans_le hC
  have hbr : 0 ≤ 3*(C p ^ 2 + e p ^ 2) - A p :=
    nonneg_of_mul_nonneg_right ((H_pos hp).le.trans (ratio_e hp)) (by positivity)
  have hu : H p ≤ c * (C p + c) * (3*(C p ^ 2 + c^2) - A p) := by
    refine (ratio_e hp).trans ?_
    gcongr
  have h := mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hC)
  unfold f φ₁
  field_simp
  linarith only [h]

theorem paired (hp : 0 < p) (h12 : p ≤ 1/12) (hb : b p ≤ c) (hC : c ≤ C p) :
    f p + H p * (C p / c - 1) ≤ max (φ₀ p (c^2)) (φ₁ p (c^2)) := by
  rcases le_total c (e p) with h | h
  · exact le_max_of_le_left (lower_interval hp h12 hb h)
  · exact le_max_of_le_right (upper_interval hp h hC)

end GS.Loss
