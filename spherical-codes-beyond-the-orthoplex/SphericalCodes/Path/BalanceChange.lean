import SphericalCodes.Path.BalanceEntry

/-! # One swap and the change of the fixed column -/
noncomputable section
namespace SC.Path.Balance
open SC.Constructions Matrix Finset
variable {m : ℕ} [NeZero m] {R L : ℝ} {e f h g : ZMod m → ℝ}

lemma sparse (t : swap e f) (p : signs e) (p' : signs f) : mass (f-e) ≤ 8 := by
  let S := univ.filter fun i => e i ≠ f i
  have hs : S.card = 4 := t.2
  rw [mass,← sum_subset (subset_univ S) (by
    intro i _ hi
    have hi' : e i = f i := by simpa [S] using hi
    simp [hi'])]
  exact (sum_le_sum (s := S) (fun i _ =>
    (abs_sub (f i) (e i)).trans (show |f i| + |e i| ≤ 2 by
      linarith only [p.le i,p'.le i]))).trans_eq (by simp [hs]; norm_num)

omit [NeZero m] in
lemma nonsingle (p : signs e) (p' : signs f) {i : ZMod m} (hi : f i ≠ e i) : i ≠ 0 := by
  rintro rfl
  exact hi (p'.2.1.trans p.2.1.symm)

lemma shift_mass (s : Size m R L) (t : swap e f) (p : Column R L e) (p' : Column R L f)
    (q : Solution R L e h) : mass (v f h - v e h) ≤ 24 := by
  refine le_trans (b := mass (f-e) * 3) ?_ (by linarith only [sparse t p.sign p'.sign])
  rw [mass,mass,Finset.sum_mul]
  apply sum_le_sum
  intro i _
  have he : (v f h - v e h) i = (f-e) i * (2 - h i) := by
    simp [v]; ring
  rw [he,abs_mul]
  by_cases hi : f i = e i
  · simp [hi]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hb : |h i| ≤ 1 := (q.entry p s i (nonsingle p.sign p'.sign hi)).trans
    ((div_le_iff₀ s.pos).mpr (by linarith only [s.lsmall,s.lp]))
  linarith only [abs_sub 2 (h i),abs_of_pos (by norm_num : (0:ℝ)<2),hb]

lemma h_change (s : Size m R L) (t : swap e f) (p : Column R L e) (p' : Column R L f)
    (q : Solution R L e h) (q' : Solution R L f g) :
    len (g-h) ≤ 100/R := by
  have hp := s.pos
  let d := v f g - v f h
  let b := v f h - v e h
  let a := v f g + v e h
  have hlen : len a ≤ 6*R :=
    (len_add _ _).trans (by linarith only [p.v_len s q.small,p'.v_len s q'.small])
  have hb : len (a ⋆ᵣ b) ≤ 6 * R * 24 :=
    (len_cv_mass _ _).trans (mul_le_mul hlen (shift_mass s t p p' q) (mass_nn _) (by positivity))
  have hd : len (a ⋆ᵣ d) ≤ R^2/50 * len (g-h) := by
    rw [show a = _ from rfl,add_cv]
    apply (len_add _ _).trans
    have hl : len d ≤ len (g-h) := v_sub p'.sign g h
    linarith only [p'.v_op s q'.small d,p.v_op s q.small d,
      mul_le_mul_of_nonneg_left hl (sq_nonneg R)]
  have he : (2*R^2) • (g-h) = (a ⋆ᵣ d + a ⋆ᵣ b) - (g ⋆ᵣ g - h ⋆ᵣ h) := by
    rw [smul_sub,q'.eqn,q.eqn,sub_sub_sub_comm,cv_sq_sub,← cv_add,
      show d + b = v f g - v e h by unfold d b; abel]
  have hle : len ((2*R^2) • (g-h)) ≤ R^2/50 * len (g-h) + 6*R*24 +
      R^2/50 * len (g-h) := by
    rw [he]
    exact (len_sub _ _).trans (add_le_add ((len_add _ _).trans (add_le_add hd hb))
      (sq_diff_len (s.ball' q'.small) (s.ball' q.small)))
  rw [len_smul,abs_of_pos (show 0 < 2*R^2 by positivity)] at hle
  rw [le_div_iff₀ hp]
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [hle,hp,mul_nonneg (sq_nonneg R) (len_nn (g-h))]

lemma cross_len (s : Size m R L) (t : swap e f) (p : Column R L e) (p' : Column R L f)
    (q : Solution R L e h) (q' : Solution R L f g) :
    len ((v f g + v e h) ⋆ᵣ f) ≤ 60*L*R^2 := by
  have hp := s.pos
  have ha := (len_cv_mass (v e h) (f-e)).trans
    (mul_le_mul (p.v_len s q.small) (sparse t p.sign p'.sign) (mass_nn _) (by positivity))
  rw [cv_sub,cv_comm _ e] at ha
  have hb := len_add (v e h ⋆ᵣ f - e ⋆ᵣ v e h) (e ⋆ᵣ v e h)
  rw [sub_add_cancel] at hb
  rw [add_cv,cv_comm _ f]
  apply (len_add _ _).trans
  have hr : R ≤ R^2 := le_self_pow₀ (by linarith only [s.rlarge]) (by norm_num)
  linarith only [ha,hb,q.sign_conv p s,q'.sign_conv p' s,hr,hp,
    mul_le_mul_of_nonneg_right s.one (sq_nonneg R)]

lemma cross_entry (s : Size m R L) (t : swap e f) (p : Column R L e) (p' : Column R L f)
    (q : Solution R L e h) (q' : Solution R L f g) (i : ZMod m) (hi : f i ≠ e i) :
    |((v f g + v e h) ⋆ᵣ f) i| ≤ 50*L*R := by
  have hr := s.pos
  have hl := s.lp
  let a := v f g + v e h
  let u := (2:ℝ) • (f+e)
  have he : len (a-u) ≤ 20*L := by
    rw [show a-u = (v f g - (2:ℝ) • f) + (v e h - (2:ℝ) • e) by unfold a u; rw [smul_add]; abel]
    exact (len_add _ _).trans (by linarith only [v_error p.sign h,v_error p'.sign g,q.small,q'.small])
  have ha := (cv_abs (a-u) f i).trans (mul_le_mul he (p'.sign_len s) (len_nn _) (by positivity))
  rw [sub_cv,Pi.sub_apply,abs_le] at ha
  have hb : |(u ⋆ᵣ f) i| ≤ 30*L*R := by
    have hc : |(f ⋆ᵣ (f-e)) i| ≤ 8 := (cv_abs_mass p'.sign.le _ _).trans
      (by simpa using sparse t p.sign p'.sign)
    rw [cv_sub,Pi.sub_apply,cv_comm f e,abs_le] at hc
    have hd := abs_le.mp (p'.off i (nonsingle p.sign p'.sign hi))
    unfold u
    rw [smul_cv,add_cv,Pi.smul_apply,smul_eq_mul,Pi.add_apply,abs_le]
    constructor <;> linarith only [hc,hd,mul_le_mul_of_nonneg_right s.one hr.le,s.rlarge]
  change |(a ⋆ᵣ f) i| ≤ _
  rw [abs_le] at hb ⊢
  constructor <;> linarith only [ha,hb]

end SC.Path.Balance
