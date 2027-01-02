import SphericalCodes.Constructions.FixedBounds

/-!
# The row error at the endpoints and under a swap

At the endpoints the cubic term determines the sign of the error.
To estimate one swap, keep its sparse part separate when taking
inner products with the fixed equation.
-/

noncomputable section
namespace SC.Constructions
open Matrix

variable {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G] {R : ℝ}
variable {e e' h h' : G → ℝ}

omit [AddCommGroup G] [DecidableEq G] in
lemma raw_total (R : ℝ) (e h : G → ℝ) :
    rowError R e h = slope R * (∑ i, e i) - e ⬝ᵥ h := by
  simp only [rowError, raw, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum, dotProduct]

lemma sign_col_len (p : SignRow R e) (s : Scale G R) (F : Fixed R e h) :
    len (e ⋆ᵣ col R e h) ≤ 10^10 * R^2 := by
  have h₁ := (s.conv e (col R e h - slope R • e)).trans
    (mul_le_mul (p.len s) (mul_le_mul_of_nonneg_left (col_error p s F.small) s.pos.le)
      (mul_nonneg s.pos.le (len_nn _)) s.pos.le)
  rw [cv_sub, cv_smul] at h₁
  have h₂ := len_add (e ⋆ᵣ col R e h - slope R • (e ⋆ᵣ e)) (slope R • (e ⋆ᵣ e))
  rw [sub_add_cancel, len_smul] at h₂
  linarith only [h₁, h₂, mul_le_mul (scale_abs s) p.fourth (len_nn _) (by norm_num), sq_nonneg R]

lemma endpoint (p : SignRow R e) (s : Scale G R) (F : Fixed R e h) :
    |2 * R^2 * rowError R e h + slope R^2 * cubic e| ≤ 10^23 * R^2 := by
  have hp := s.pos
  let v := col R e h
  let u : G → ℝ := slope R • e
  have hu := p.even.smul (slope R)
  have hv : sym v := col_sym p F.even
  have hu₁ : len (e ⋆ᵣ (v+u)) ≤ 10^11 * R^2 := by
    rw [cv_add]
    refine (len_add _ _).trans ?_
    unfold v u
    rw [cv_smul, len_smul]
    linarith only [sign_col_len p s F, mul_le_mul (scale_abs s) p.fourth (len_nn _)
      (by norm_num), sq_nonneg R]
  have h₁ : |e ⬝ᵥ (v ⋆ᵣ v - u ⋆ᵣ u)| ≤ 10^20 * R^2 := by
    rw [cv_sq_sub, (hv.add hu).dot_cv e, cv_comm (v+u) e]
    refine (abs_dot _ _).trans ?_
    exact (mul_le_mul hu₁ (col_error p s F.small) (len_nn _) (by positivity)).trans_eq (by ring)
  have h₂ : |e ⬝ᵥ (h ⋆ᵣ h)| ≤ 10^16 * R^2 := by
    rw [F.even.dot_cv e, cv_comm]
    have hm := (s.conv e h).trans (mul_le_mul (p.len s) (mul_le_mul_of_nonneg_left
      F.small hp.le) (mul_nonneg hp.le (len_nn _)) hp.le)
    refine (abs_dot _ _).trans ?_
    exact (mul_le_mul hm F.small (len_nn _) (by positivity)).trans_eq (by ring)
  have h₃ : |2 * R^2 * (slope R * ∑ i, e i)| ≤ 12*R^2 := by
    rw [abs_mul, abs_of_pos (show 0 < 2*R^2 by positivity), abs_mul]
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul (scale_abs s) p.balance
      (abs_nonneg _) (by norm_num)) (sq_nonneg R)]
  have he : 2*R^2 * (e ⬝ᵥ h) = e ⬝ᵥ (v ⋆ᵣ v) - e ⬝ᵥ (h ⋆ᵣ h) := by
    rw [← smul_eq_mul, ← dotProduct_smul, F.eqn, dotProduct_sub]
  have he' : e ⬝ᵥ (u ⋆ᵣ u) = slope R ^ 2 * cubic e := by
    unfold u cubic
    rw [smul_cv, cv_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [dotProduct_sub, he'] at h₁
  rw [raw_total, mul_sub, he]
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [h₁, h₂, h₃, sq_nonneg R]

omit [DecidableEq G] in
lemma Step.shift_mass (t : Step R e e') (s : Scale G R) (hh : ∀ i, |h i| ≤ 5) :
    mass (raw R e' h - raw R e h) ≤ 56 := by
  have he (i : G) : (raw R e' h - raw R e h) i = (e'-e) i * (slope R - h i) := by
    simp only [raw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
    ring
  refine le_trans (b := mass (e'-e) * 7) ?_ (by linarith only [t.sparse])
  rw [mass, mass, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [he, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  linarith only [abs_sub (slope R) (h i), scale_abs s, hh i]

lemma Step.center_mass (t : Step R e e') (s : Scale G R) (F : Fixed R e h) (p : SignRow R e) :
    mass (col R e' h - col R e h) ≤ 112 := by
  let b := raw R e' h - raw R e h
  have hb : mass b ≤ 56 := t.shift_mass s (F.entry p s)
  have hm : mass (off G) = 1 := by
    have hnn (i : G) : 0 ≤ off G i := by
      rw [off, s.card]
      split
      · exact le_rfl
      · exact inv_nonneg.mpr (by linarith [s.sq_large])
    simpa only [mass, abs_of_nonneg (hnn _)] using s.off_total
  rw [col, col, center_sub, center]
  apply (mass_sub _ _).trans
  rw [mass_smul, hm]
  unfold b at *
  linarith only [hb, abs_total (raw R e' h - raw R e h)]

lemma Step.h_change (t : Step R e e') (s : Scale G R) (p : SignRow R e)
    (p' : SignRow R e') (F : Fixed R e h) (F' : Fixed R e' h') :
    len (h'-h) ≤ 10^4/R := by
  have hp := s.pos
  let v := col R e h
  let v' := col R e' h'
  let d := col R e' h' - col R e' h
  let b := col R e' h - col R e h
  have hlen : len (v'+v) ≤ 6*R :=
    (len_add _ _).trans (by linarith only [col_len p s F.small, col_len p' s F'.small])
  have hb : len ((v'+v) ⋆ᵣ b) ≤ 6 * R * 112 :=
    (len_cv_mass _ _).trans (mul_le_mul hlen (t.center_mass s F p) (mass_nn _) (by positivity))
  have hd : len ((v'+v) ⋆ᵣ d) ≤ R^2/50 * len (h'-h) := by
    rw [add_cv]
    apply (len_add _ _).trans
    have hl : len d ≤ len (h'-h) := col_sub p' s h' h
    have h₁ : len (v' ⋆ᵣ d) ≤ R^2/100 * len d := col_operator p' s F'.small d
    have h₂ : len (v ⋆ᵣ d) ≤ R^2/100 * len d := col_operator p s F.small d
    linarith only [h₁, h₂, mul_le_mul_of_nonneg_left hl (sq_nonneg R)]
  have he : (2*R^2) • (h'-h) =
      ((v'+v) ⋆ᵣ d + (v'+v) ⋆ᵣ b) - (h' ⋆ᵣ h' - h ⋆ᵣ h) := by
    rw [smul_sub, F'.eqn, F.eqn, sub_sub_sub_comm, cv_sq_sub,
      ← cv_add, show d + b = v'-v by unfold d b v' v; abel]
  have hle : len ((2*R^2) • (h'-h)) ≤ R^2/50 * len (h'-h) + 6*R*112 +
      R^2/50 * len (h'-h) := by
    rw [he]
    exact (len_sub _ _).trans (add_le_add ((len_add _ _).trans (add_le_add hd hb))
      (sq_diff_len (ball_operator s F'.small) (ball_operator s F.small)))
  rw [len_smul, abs_of_pos (show 0 < 2*R^2 by positivity)] at hle
  rw [le_div_iff₀ hp]
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [hle, hp, mul_nonneg (sq_nonneg R) (len_nn (h'-h))]

end SC.Constructions
