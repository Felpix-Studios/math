import SphericalCodes.Affine.Orders

/-! # The affine upper bounds in units of d⁻³ᐟ⁴ -/
noncomputable section
namespace SC.Affine
open EndStatement Filter Asymptotics
open scoped Topology

def scale (d : ℕ) : ℝ := (d:ℝ) ^ (3/4:ℝ)

lemma scale_eq (d : ℕ) : scale d = √(d:ℝ) * √(√(d:ℝ)) := by
  unfold scale
  rw [show (3/4:ℝ) = 1/2 + (1/2)*(1/2) by norm_num,
    Real.rpow_add_of_nonneg (Nat.cast_nonneg _) (by norm_num) (by norm_num),
    Real.rpow_mul (Nat.cast_nonneg _)]
  simp only [Real.sqrt_eq_rpow]

lemma scale_sq (d : ℕ) : (d:ℝ) ^ (3/2:ℝ) = scale d ^ 2 := by
  rw [scale,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

lemma scale_pos {d : ℕ} (hd : 0 < d) : 0 < scale d := by unfold scale; positivity

lemma scale_top : Tendsto scale atTop atTop := by
  simp_rw [show scale = fun d : ℕ => √(d:ℝ) * √(√(d:ℝ)) from funext scale_eq]
  exact root_tendsto.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp root_tendsto)

lemma scale_small : Tendsto (fun d : ℕ => scale d / d) atTop (𝓝 0) := by
  refine ((Real.tendsto_sqrt_atTop.comp root_tendsto).const_div_atTop 1).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with d hd
  have hr : 0 < √(d:ℝ) := by positivity
  change 1 / √(√(d:ℝ)) = scale d / d
  rw [scale_eq,div_eq_div_iff (by positivity) (by positivity), mul_assoc,
    Real.mul_self_sqrt hr.le,Real.mul_self_sqrt (Nat.cast_nonneg _),one_mul]

lemma profile_small (k : ℕ → ℕ) {c : ℝ}
    (hk : Tendsto (fun d => (k d:ℝ) / scale d) atTop (𝓝 c)) :
    Tendsto (fun d => (k d:ℝ) / (d:ℝ)) atTop (𝓝 0) := by
  have h := hk.mul scale_small
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with d hd
  rw [← mul_div_assoc,div_mul_cancel₀ _ (scale_pos hd).ne']

def factor (k : ℕ → ℕ) (u : ℝ) (d : ℕ) :=
  scale d / (((order d:ℝ)-u) * √(args k d:ℝ))

def rounding (k : ℕ → ℕ) (d : ℕ) := 1 / √(args k d:ℝ)

def ratio (k : ℕ → ℕ) (d : ℕ) := (cut (order d) (k d):ℝ) / √(args k d:ℝ)

def majorant (k : ℕ → ℕ) (d : ℕ) :=
  (k d:ℝ) / scale d * factor k 2 d + rounding k d

variable (prime_supply : PrimeSupply) (k : ℕ → ℕ)

include prime_supply in
lemma factor_limit (hk : Tendsto (fun d => (k d:ℝ) / (d:ℝ)) atTop (𝓝 0)) (u : ℝ) :
    Tendsto (factor k u) atTop (𝓝 1) := by
  have ha := (args_ratio prime_supply k hk).sqrt
  simp only [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_one] at ha
  have h := ((order_shift prime_supply u).mul ha).inv₀ (by norm_num)
  simp only [mul_one, inv_one] at h
  refine h.congr' (Eventually.of_forall fun d => ?_)
  rw [factor,scale_eq,div_mul_div_comm,inv_div]

include prime_supply in
lemma rounding_limit (hk : Tendsto (fun d => (k d:ℝ) / (d:ℝ)) atTop (𝓝 0)) :
    Tendsto (rounding k) atTop (𝓝 0) :=
  (Real.tendsto_sqrt_atTop.comp (args_tendsto prime_supply k hk)).const_div_atTop 1

include prime_supply in
lemma majorant_limit {c : ℝ} (hk : Tendsto (fun d => (k d:ℝ) / scale d) atTop (𝓝 c)) :
    Tendsto (majorant k) atTop (𝓝 c) := by
  have h := profile_small k hk
  unfold majorant
  simpa only [mul_one,add_zero] using
    (hk.mul (factor_limit prime_supply k h 2)).add (rounding_limit prime_supply k h)

lemma ratio_le {d : ℕ} (hq : 3 ≤ order d) (hd : 0 < d) :
    ratio k d ≤ majorant k d := by
  have hq' : 0 < (order d:ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (show 2 < order d from hq))
  have h := Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg (k d)) hq'.le)
  refine (div_le_div_of_nonneg_right h.le (Real.sqrt_nonneg (args k d:ℝ))).trans_eq ?_
  rw [majorant, factor, rounding, add_div, ← mul_div_assoc,
    div_mul_cancel₀ _ (scale_pos hd).ne']
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma beta_eq {d : ℕ} (hl : 2 ≤ args k d) :
    beta (order d) (args k d) = alpha (order d) (args k d) * ratio k d := by
  have hsum : args k d + cut (order d) (k d) = order d := by
    unfold args length at *
    omega
  have he : (order d:ℝ) - args k d = cut (order d) (k d) := by
    rw [sub_eq_iff_eq_add, add_comm]; exact_mod_cast hsum.symm
  rw [beta,alpha,ratio,he,div_mul_div_comm,one_mul,mul_assoc,
    Real.mul_self_sqrt (Nat.cast_nonneg _), mul_comm ((order d:ℝ)-1)]

lemma factor_eq (d : ℕ) :
    factor k 1 d = scale d * alpha (order d) (args k d) := by
  rw [factor,alpha,mul_one_div]

include prime_supply in
lemma envelope (hk : Tendsto (fun d => (k d:ℝ) / (d:ℝ)) atTop (𝓝 0)) :
    ∀ᶠ d in atTop,
      scale d * ρ d (2*d+k d) ≤ factor k 1 d * max 1 (majorant k d) ∧
      (majorant k d ≤ 1 → scale d * ρ d (2*d+k d) ≤ factor k 1 d / (2 - majorant k d)) := by
  filter_upwards [order_prime,eventually_gt_atTop 0,
    (args_tendsto prime_supply k hk).eventually (eventually_ge_atTop (2:ℝ))] with d hq hd hl
  have hl' : 2 ≤ args k d := by exact_mod_cast hl
  have ha := alpha_pos hq.1 hl'
  have hr := ratio_le k hq.1 hd
  have hp := scale_pos hd
  obtain ⟨hu,hv⟩ := bounds hq.1 hq.2 (order_sq d) hl' hd
  have hb : beta (order d) (args k d) ≤ alpha (order d) (args k d) * majorant k d := by
    rw [beta_eq k hl']
    exact mul_le_mul_of_nonneg_left hr ha.le
  rw [factor_eq]
  constructor
  · apply (mul_le_mul_of_nonneg_left hu hp.le).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp.le
    exact max_le (le_mul_of_one_le_right ha.le (le_max_left _ _))
      (hb.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) ha.le))
  · intro h
    have hβ := hb.trans (mul_le_of_le_one_right ha.le h)
    have h2 : 0 < 2 - majorant k d := by linarith
    apply (mul_le_mul_of_nonneg_left (hv hβ) hp.le).trans
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hp.le
    change adjusted (order d) (args k d) ≤ _
    rw [adjusted,div_le_div_iff₀ (by linarith) h2]
    linarith only [mul_le_mul_of_nonneg_left hb ha.le]

end SC.Affine
