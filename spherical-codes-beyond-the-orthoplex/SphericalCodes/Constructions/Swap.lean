import SphericalCodes.Constructions.RowChange

/-!
# Controlling the error in one step
-/

noncomputable section
namespace SC.Constructions
open Matrix

variable {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G] {R : ℝ}
variable {e e' h h' : G → ℝ}

lemma Step.entry (t : Step R e e') (s : Scale G R) (p : SignRow R e)
    (F : Fixed R e h) (i : G) (hi : e' i ≠ e i) : |h i| ≤ 10^32/R := by
  let v := col R e h
  let u : G → ℝ := slope R • e
  have hp := s.pos
  have hu : len u ≤ 2 * R := by
    rw [show u = _ from rfl, len_smul]
    exact mul_le_mul (scale_abs s) (p.len s) (len_nn _) (by norm_num)
  have h₁ : |(v ⋆ᵣ v - u ⋆ᵣ u) i| ≤ 5*R*10^9 := by
    rw [cv_sq_sub]
    have hl : len (v + u) ≤ 5*R := (len_add _ _).trans
      (by unfold v; linarith only [col_len p s F.small, hu])
    exact (cv_abs _ _ _).trans (mul_le_mul hl (col_error p s F.small) (len_nn _) (by positivity))
  have h₂ : |(u ⋆ᵣ u) i| ≤ 2 * (2 * (10^30 * R)) := by
    unfold u
    rw [smul_cv, cv_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, abs_mul,
      abs_mul]
    exact mul_le_mul (scale_abs s)
      (mul_le_mul (scale_abs s) (t.changed i hi) (abs_nonneg _) (by norm_num))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
  have h₃ := (cv_abs h h i).trans (mul_self_le_mul_self (len_nn _) F.small)
  have he := congrFun F.eqn i
  change (2*R^2) * h i = (v ⋆ᵣ v) i - (h ⋆ᵣ h) i at he
  have h₄ := abs_sub ((v ⋆ᵣ v) i) ((h ⋆ᵣ h) i)
  rw [← he, abs_mul, abs_of_pos (show 0 < 2*R^2 by positivity)] at h₄
  rw [Pi.sub_apply, abs_le] at h₁
  rw [le_div_iff₀ hp]
  apply (mul_le_mul_iff_right₀ hp).mp
  have h₅ : |(v ⋆ᵣ v) i| ≤ 5*R*10^9 + 2*(2*(10^30*R)) := by
    rw [abs_le] at h₂ ⊢
    constructor <;> linarith only [h₁, h₂]
  linarith only [h₃, h₄, h₅, s.large]

omit [DecidableEq G] in
lemma Step.cross (t : Step R e e') (s : Scale G R) (p : SignRow R e)
    (p' : SignRow R e') (i : G) (hi : e' i ≠ e i) :
    |((e'+e) ⋆ᵣ e') i| ≤ 10^31 * R := by
  have ha : |(e ⋆ᵣ (e'-e)) i| ≤ 8 := (cv_abs_mass p.abs _ _).trans (by simpa using t.sparse)
  have hb : |(e' ⋆ᵣ (e'-e)) i| ≤ 8 := (cv_abs_mass p'.abs _ _).trans (by simpa using t.sparse)
  rw [cv_sub, Pi.sub_apply, abs_le] at ha
  rw [cv_sub, Pi.sub_apply, cv_comm e' e, abs_le] at hb
  rw [add_cv, Pi.add_apply, abs_le]
  have hc := abs_le.mp (t.changed i hi)
  constructor <;> linarith only [hc, ha, hb, s.large]

lemma Step.cross_len (t : Step R e e') (s : Scale G R) (p : SignRow R e)
    (p' : SignRow R e') (F : Fixed R e h) (F' : Fixed R e' h') :
    len ((col R e' h' + col R e h) ⋆ᵣ e') ≤ 10^11 * R^2 := by
  have hp := s.pos
  have ha := (len_cv_mass (col R e h) (e'-e)).trans
    (mul_le_mul (col_len p s F.small) t.sparse (mass_nn _) (by positivity))
  rw [cv_sub, cv_comm _ e] at ha
  have hb := len_add (col R e h ⋆ᵣ e' - e ⋆ᵣ col R e h) (e ⋆ᵣ col R e h)
  rw [sub_add_cancel] at hb
  rw [add_cv, cv_comm _ e']
  apply (len_add _ _).trans
  linarith only [ha, hb, sign_col_len p s F, sign_col_len p' s F',
    le_self_pow₀ (s.big (by norm_num : (1:ℝ) ≤ 10^120)) (by norm_num : (2:ℕ) ≠ 0), hp]

lemma Step.cross_entry (t : Step R e e') (s : Scale G R) (p : SignRow R e)
    (p' : SignRow R e') (F : Fixed R e h) (F' : Fixed R e' h') (i : G) (hi : e' i ≠ e i) :
    |((col R e' h' + col R e h) ⋆ᵣ e') i| ≤ 10^32 * R := by
  let w := col R e' h' + col R e h
  let v := slope R • (e'+e)
  have he : len (w-v) ≤ 2*10^9 := by
    rw [show w - v = (col R e' h' - slope R • e') + (col R e h - slope R • e) by
      unfold w v; rw [smul_add]; abel]
    exact (len_add _ _).trans (by linarith only [col_error p s F.small, col_error p' s F'.small])
  have ha := (cv_abs (w-v) e' i).trans (mul_le_mul he (p'.len s) (len_nn _) (by norm_num))
  rw [sub_cv, Pi.sub_apply, abs_le] at ha
  have hb : |(v ⋆ᵣ e') i| ≤ 2 * (10^31 * R) := by
    unfold v
    rw [smul_cv, Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul (scale_abs s) (t.cross s p p' i hi) (abs_nonneg _) (by norm_num)
  change |(w ⋆ᵣ e') i| ≤ _
  rw [abs_le] at hb ⊢
  constructor <;> linarith only [ha, hb, s.pos]

lemma Step.dot_change (t : Step R e e') (s : Scale G R) (p : SignRow R e)
    (p' : SignRow R e') (F : Fixed R e h) (F' : Fixed R e' h') :
    |e' ⬝ᵥ (h'-h)| ≤ 10^40/R := by
  have hp := s.pos
  let v := col R e h
  let v' := col R e' h'
  let W := (v'+v) ⋆ᵣ e'
  let b := raw R e' h - raw R e h
  let d := col R e' h' - col R e' h
  have hb : mass b ≤ 56 := t.shift_mass s (F.entry p s)
  have hd : len d ≤ 10^4/R := (col_sub p' s h' h).trans (t.h_change s p p' F F')
  have hW : len W ≤ 10^11 * R^2 := t.cross_len s p p' F F'
  have h₁ : |W ⬝ᵥ b| ≤ 56 * (10^32 * R) := by
    rw [dotProduct_comm]
    apply le_trans (abs_dot_mass b W (c := 10^32 * R) ?_)
    · exact mul_le_mul_of_nonneg_right hb (by positivity)
    · intro i hi
      exact t.cross_entry s p p' F F' i (fun he ↦ hi (by simp [b, raw, he]))
  have h₂ : |W ⬝ᵥ d| ≤ 10^15*R := by
    apply (abs_dot W d).trans
    refine (mul_le_mul hW hd (len_nn _) (by positivity)).trans ?_
    field_simp
    norm_num
  have h₃ : |W ⬝ᵥ ((∑ i, b i) • off G)| ≤ 10^15*R := by
    apply (abs_dot _ _).trans
    rw [len_smul]
    refine (mul_le_mul hW (mul_le_mul ((abs_total b).trans hb) s.off_len (len_nn _)
      (by norm_num)) (mul_nonneg (abs_nonneg _) (len_nn _)) (by positivity)).trans ?_
    field_simp
    norm_num
  have h₄ : |((h'+h) ⋆ᵣ e') ⬝ᵥ (h'-h)| ≤ 10^15*R := by
    have ha : len (h'+h) ≤ 2 * 10^8 := (len_add _ _).trans (by linarith only [F.small, F'.small])
    have hc := (s.conv (h'+h) e').trans
      (mul_le_mul ha (mul_le_mul_of_nonneg_left (p'.len s) hp.le)
        (mul_nonneg hp.le (len_nn _)) (by norm_num))
    refine (abs_dot _ _).trans ((mul_le_mul hc (t.h_change s p p' F F') (len_nn _)
      (by positivity)).trans ?_)
    field_simp
    norm_num
  have he : (2*R^2) • (h'-h) = (v'+v) ⋆ᵣ (d + center b) - (h'+h) ⋆ᵣ (h'-h) := by
    have hb' : center b = col R e' h - col R e h := (center_sub _ _).symm
    rw [smul_sub, F'.eqn, F.eqn, sub_sub_sub_comm, cv_sq_sub, cv_sq_sub, hb',
      show d + (col R e' h - col R e h) = v'-v by unfold d v' v; abel]
  have hv : sym (v'+v) := (col_sym p' F'.even).add (col_sym p F.even)
  have he' := congrArg (fun y ↦ e' ⬝ᵥ y) he
  change e' ⬝ᵥ _ = e' ⬝ᵥ _ at he'
  rw [dotProduct_smul, smul_eq_mul, dotProduct_sub e' ((v'+v) ⋆ᵣ (d + center b)),
    hv.dot_cv, (F'.even.add F.even).dot_cv, dotProduct_add, center, dotProduct_sub _ b] at he'
  change 2*R^2*(e' ⬝ᵥ (h'-h)) =
    W ⬝ᵥ d + (W ⬝ᵥ b - W ⬝ᵥ ((∑ i, b i) • off G)) - ((h'+h) ⋆ᵣ e') ⬝ᵥ (h'-h) at he'
  rw [le_div_iff₀ hp]
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [mul_comm |e' ⬝ᵥ (h'-h)|, ← mul_assoc, ← abs_of_pos (show 0 < R*R by positivity), ← abs_mul]
  rw [abs_le] at h₁ h₂ h₃ h₄ ⊢
  constructor <;> linarith only [he', h₁, h₂, h₃, h₄, hp]

lemma Step.error_change (t : Step R e e') (s : Scale G R) (p : SignRow R e)
    (p' : SignRow R e') (F : Fixed R e h) (F' : Fixed R e' h') :
    |rowError R e' h' - rowError R e h| ≤ 10^44/R := by
  have h₁ := t.dot_change s p p' F F'
  have h₂ : |(e'-e) ⬝ᵥ h| ≤ 8 * (10^32/R) := by
    apply le_trans (abs_dot_mass (e'-e) h (c := 10^32/R) ?_)
    · exact mul_le_mul_of_nonneg_right t.sparse (div_nonneg (by norm_num) s.pos.le)
    · intro i hi
      exact t.entry s p F i (sub_ne_zero.mp hi)
  rw [raw_total, raw_total, t.balanced]
  rw [dotProduct_sub, abs_le] at h₁
  rw [sub_dotProduct, abs_le] at h₂
  rw [abs_le]
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁, h₂, inv_pos.mpr s.pos]

end SC.Constructions
