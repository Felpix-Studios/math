import SphericalCodes.Constructions.FixedColumn

/-!
# Positivity and normalization of the fixed column

The fixed equation implies a quadratic form inequality by convolution
with any test vector. It also gives a scalar equation for the diagonal.
-/

noncomputable section
namespace SC.Constructions
open Matrix

variable {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G] {R : ℝ}
variable {e h : G → ℝ}

lemma Fixed.total (F : Fixed R e h) (s : Scale G R) : ∑ i, h i = 0 := by
  have ht := congrArg (fun f : G → ℝ ↦ ∑ i, f i) F.eqn
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, ← Finset.mul_sum,
    Finset.sum_sub_distrib, cv_sum] at ht
  have hcol : ∑ i, col R e h i = 0 := s.center_total _
  rw [hcol, mul_zero, zero_sub] at ht
  have hsmall := ((abs_total h).trans (s.mass h)).trans
    (mul_le_mul_of_nonneg_left F.small s.pos.le)
  have hlarge : 10^8 * R ≤ R^2 := by
    linarith only [mul_le_mul_of_nonneg_right (s.big (show (10:ℝ)^8 ≤ 10^120 by norm_num)) s.pos.le]
  have hh : 0 < 2*R^2 + ∑ i, h i := by
    linarith only [(abs_le.mp hsmall).1, hlarge, s.sq_large]
  apply (mul_eq_zero.mp (show (2*R^2 + ∑ i, h i) * (∑ i, h i) = 0 by linarith only [ht])).resolve_left
  exact hh.ne'

lemma Fixed.entry (F : Fixed R e h) (p : SignRow R e) (s : Scale G R) (i : G) :
    |h i| ≤ 5 := by
  have hr := s.pos
  apply (mul_le_mul_iff_right₀ (show 0 < 2*R^2 by positivity)).mp
  have he := congrFun F.eqn i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at he
  have hc := col_len p s F.small
  have hc₂ := mul_self_le_mul_self (len_nn _) hc
  have hh₂ := mul_self_le_mul_self (len_nn _) F.small
  have habs := (abs_sub _ _).trans
    (add_le_add ((cv_abs _ _ i).trans hc₂) ((cv_abs _ _ i).trans hh₂))
  rw [← he, abs_mul, abs_of_pos (show 0 < 2*R^2 by positivity)] at habs
  linarith only [habs, s.sq_large]

lemma Fixed.positive (F : Fixed R e h) (p : SignRow R e) (s : Scale G R) (x : G → ℝ) :
    0 ≤ x ⬝ᵥ (h ⋆ᵣ x) := by
  let v := col R e h
  have hv : sym v := col_sym p F.even
  have hr := s.pos
  have he : (2 * R^2) • (h ⋆ᵣ x) = v ⋆ᵣ (v ⋆ᵣ x) - h ⋆ᵣ (h ⋆ᵣ x) := by
    rw [← smul_cv, F.eqn, sub_cv, cv_assoc, cv_assoc]
  have hl : len (h ⋆ᵣ x) ≤ len (v ⋆ᵣ x) := by
    have hnorm := congrArg len he
    rw [len_smul, abs_of_pos (show 0 < 2 * R^2 by positivity)] at hnorm
    have hbound := (len_sub _ _).trans (add_le_add (col_operator p s F.small (v ⋆ᵣ x))
      (ball_operator s F.small (h ⋆ᵣ x)))
    have hn : 0 ≤ len (v ⋆ᵣ x) := len_nn _
    apply (mul_le_mul_iff_right₀ (show 0 < R^2 by positivity)).mp
    unfold v at *
    linarith only [hnorm, hbound, mul_nonneg (sq_nonneg R) hn]
  have he' := congrArg (fun y ↦ x ⬝ᵥ y) he
  simp only [dotProduct_smul, smul_eq_mul, dotProduct_sub, hv.dot_cv x, F.even.dot_cv x,
    ← len_sq_dot] at he'
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2*R^2 by positivity)
  rw [dotProduct_comm x, he']
  exact sub_nonneg.mpr (pow_le_pow_left₀ (len_nn _) hl 2)

lemma Fixed.diag_nonneg (F : Fixed R e h) (p : SignRow R e) (s : Scale G R) : 0 ≤ h 0 := by
  simpa [cv_apply, Pi.single_apply] using F.positive p s (Pi.single 0 1)

lemma Fixed.le_diag (F : Fixed R e h) (p : SignRow R e) (s : Scale G R) (x : G) :
    h x ≤ h 0 := by
  have hpos := F.positive p s (Pi.single 0 1 - Pi.single x 1)
  rw [sub_dotProduct, single_dotProduct, single_dotProduct, cv_sub] at hpos
  simp [cv_apply, Pi.single_apply, F.even x] at hpos
  linarith

lemma center_sq (s : Scale G R) {f : G → ℝ} (h : f 0 = 0) :
    len (center f)^2 = len f ^ 2 - (∑ i, f i)^2 / (R^2 - 1) := by
  rw [len_sq_dot, len_sq_dot, center, sub_dotProduct, dotProduct_sub, dotProduct_smul,
    smul_dotProduct, dotProduct_sub, dotProduct_smul, dotProduct_comm (off G) f,
    s.off_dot f h, s.off_dot _ (by simp [off]), s.off_total, smul_eq_mul, smul_eq_mul,
    smul_eq_mul]
  ring

lemma raw_sq (p : SignRow R e) (s : Scale G R) (F : Fixed R e h) :
    len (raw R e h)^2 = R^2 * slope R ^ 2 + len h ^ 2 - (slope R - h 0)^2 := by
  have hi (i : G) : raw R e h i ^ 2 =
      slope R ^ 2 - 2 * slope R * h i + h i ^ 2 - (if i = 0 then (slope R - h 0)^2 else 0) := by
    by_cases hz : i = 0
    · simp [hz, raw, p.zero]
      ring
    · rw [if_neg hz, sub_zero]
      have hs : e i ^ 2 = 1 := by rw [← sq_abs, p.signs i hz, one_pow]
      simp only [raw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
      rw [mul_comm (slope R), ← mul_sub, mul_pow, hs]
      ring
  rw [len_sq, len_sq]
  simp only [hi, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, F.total s, mul_zero, sub_zero,
    s.card, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma Fixed.diagonal (F : Fixed R e h) (p : SignRow R e) (s : Scale G R) :
    R^2 * (slope R^2 - 2*h 0) = (slope R - h 0)^2 + rowError R e h ^ 2 / (R^2-1) := by
  have he := congrFun F.eqn 0
  rw [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, (col_sym p F.even).cv_zero, F.even.cv_zero,
    ← len_sq_dot, ← len_sq_dot, col, center_sq s (by simp [raw, p.zero]), raw_sq p s F] at he
  unfold rowError
  linarith only [he]

lemma Fixed.cap (F : Fixed R e h) (p : SignRow R e) (s : Scale G R)
    (hr : |rowError R e h| ≤ 10^44/R) (i : G) (hi : i ≠ 0) :
    h i + |col R e h i| ≤ 2 := by
  have hp := s.pos
  have hm : 0 < R^2 - 1 := by linarith [s.sq_large]
  have he := F.diagonal p s
  have hc : h 0 ≤ slope R := by
    apply (mul_le_mul_iff_right₀ (show 0 < R^2 by positivity)).mp
    have hnn : 0 ≤ R^2 * (slope R^2 - 2*h 0) := by rw [he]; positivity
    linarith only [hnn, mul_nonneg (sq_nonneg R) (mul_nonneg
      (show 0 ≤ slope R by linarith [s.slope_bounds]) (sub_nonneg.mpr s.slope_bounds.2))]
  have hv : col R e h i = e i * (slope R - h i) - rowError R e h / (R^2 - 1) := by
    simp only [col, center, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, off, if_neg hi, s.card]
    rw [← rowError, ← div_eq_mul_inv]
    simp only [raw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
    ring
  rw [hv]
  apply le_trans (add_le_add le_rfl (abs_sub _ _))
  rw [abs_mul, p.signs _ hi, one_mul, abs_of_nonneg (sub_nonneg.mpr ((F.le_diag p s i).trans hc)),
    abs_div, abs_of_pos hm]
  have hcost : 10^44/R / (R^2 - 1) ≤ 10^45/R^3 := by
    field_simp
    linarith [s.sq_large]
  unfold slope
  linarith only [(div_le_div_of_nonneg_right hr hm.le).trans hcost]

lemma Fixed.close (F : Fixed R e h) (p : SignRow R e) (s : Scale G R)
    (hr : |rowError R e h| ≤ 10^44/R) : 2 - 10^46/R^3 ≤ h 0 := by
  have hp := s.pos
  have hm : 0 < R^2 - 1 := by linarith [s.sq_large]
  have h₁ := F.diag_nonneg p s
  have h₂ : h 0 ≤ 2 := by
    have hnn : 0 ≤ R^2 * (slope R^2 - 2*h 0) := by rw [F.diagonal p s]; positivity
    have hnn' := nonneg_of_mul_nonneg_right hnn (show 0 < R^2 by positivity)
    nlinarith [s.slope_bounds]
  have h₃ : (slope R - h 0)^2 ≤ 2 * (2 - h 0) + 4 * (10^45/R^3) := by
    have hs := s.slope_bounds
    nlinarith [show 10^45/R^3 = 2 - slope R by unfold slope; ring]
  have h₄ : rowError R e h ^ 2 / (R^2-1) ≤ R^2 * (10^45/R^3) := by
    have ha := pow_le_pow_left₀ (abs_nonneg _) hr 2
    rw [sq_abs] at ha
    apply (div_le_div_of_nonneg_right ha hm.le).trans
    field_simp
    nlinarith only [s.large, s.sq_large, mul_le_mul_of_nonneg_right s.large hp.le]
  let z := 10^45 / R^3
  have hz : 0 ≤ z := by unfold z; positivity
  have ha : 4 - 4*z ≤ slope R^2 := by unfold z slope; nlinarith [sq_nonneg (10^45/R^3)]
  have hb : 0 ≤ (R^2-2)*(2-h 0) := mul_nonneg (by linarith [s.sq_large]) (by linarith)
  have hc : 0 ≤ (R^2-4)*z := mul_nonneg (by linarith [s.sq_large]) hz
  apply (mul_le_mul_iff_right₀ (show 0 < R^2 by positivity)).mp
  rw [show 10^46/R^3 = 10*z by unfold z; ring]
  unfold z at *
  linarith only [F.diagonal p s, h₃, h₄, hb, hc, mul_le_mul_of_nonneg_left ha (sq_nonneg R),
    mul_nonneg (sq_nonneg R) hz]

end SC.Constructions
