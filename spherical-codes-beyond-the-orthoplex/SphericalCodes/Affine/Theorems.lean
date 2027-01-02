import SphericalCodes.Affine.Scales

/-! # Upper bounds from the affine construction at and beyond the transition -/
noncomputable section
namespace SC.Affine
open EndStatement Filter Asymptotics
open scoped Topology

variable (prime_supply : PrimeSupply)
include prime_supply

/-- The two terms in the unshifted bound, in units of d⁻³ᐟ⁴. -/
lemma scaled_upper (k : ℕ → ℕ) (hk : Tendsto (fun d => (k d:ℝ) / (d:ℝ)) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, scale d * ρ d (2*d+k d) ≤
      (1+ε) * max 1 ((k d:ℝ)/scale d) := by
  have h := (factor_limit prime_supply k hk 1).mul
    ((tendsto_const_nhds (x := (1:ℝ))).max
      ((factor_limit prime_supply k hk 2).add (rounding_limit prime_supply k hk)))
  simp only [add_zero,max_self,mul_one] at h
  filter_upwards [envelope prime_supply k hk,
    h.eventually_le_const (by linarith : (1:ℝ) < 1 + ε),
    (factor_limit prime_supply k hk 1).eventually_const_lt zero_lt_one,
    (factor_limit prime_supply k hk 2).eventually_const_lt zero_lt_one]
      with d hd h1 ha hb
  let t := max 1 ((k d:ℝ) / scale d)
  have ht : 1 ≤ t := le_max_left _ _
  have hm : max 1 (majorant k d) ≤ max 1 (factor k 2 d + rounding k d) * t := by
    apply max_le
    · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) ht
    · have hr : 0 ≤ rounding k d := by unfold rounding; positivity
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans ht))
      rw [add_mul,majorant,mul_comm (factor k 2 d)]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) hb.le)
        (le_mul_of_one_le_right hr ht)
  refine hd.1.trans ((mul_le_mul_of_nonneg_left hm ha.le).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 (zero_le_one.trans ht)

/-- The unshifted affine upper bound when k = o(d). -/
theorem large_upper (k : ℕ → ℕ)
    (hk : (fun d => (k d:ℝ)) =o[atTop] (fun d => (d:ℝ))) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ρ d (2*d+k d) ≤
      (1+ε) * max (1 / (d:ℝ)^(3/4:ℝ)) ((k d:ℝ) / (d:ℝ)^(3/2:ℝ)) := by
  filter_upwards [scaled_upper prime_supply k hk.tendsto_div_nhds_zero ε hε,
    eventually_gt_atTop 0] with d hd hp
  rw [scale_sq, sq, ← div_div, ← scale, max_div_div_right (scale_pos hp).le,
    ← mul_div_assoc,le_div_iff₀ (scale_pos hp),mul_comm]
  exact hd

/-- Upper profile from the shifted construction below c = 1 and the
unshifted construction at or above c = 1. -/
theorem profile_upper (k : ℕ → ℕ) (c : ℝ) (_hc : 0 ≤ c)
    (hk : Tendsto (fun d => (k d : ℝ) / (d:ℝ)^(3/4:ℝ)) atTop (𝓝 c))
    (α : ℝ) (hα : (if c ≤ 1 then 1/(2-c) else c) < α) :
    ∀ᶠ d : ℕ in atTop, (d:ℝ)^(3/4:ℝ) * ρ d (2*d+k d) < α := by
  have hs := profile_small k hk
  have hu := envelope prime_supply k hs
  have ha := factor_limit prime_supply k hs 1
  have hb := majorant_limit prime_supply k hk
  rcases lt_or_ge c 1 with hc | hc
  · rw [if_pos hc.le] at hα
    have h := ha.div (hb.const_sub 2) (by linarith)
    filter_upwards [hu,h.eventually_lt_const hα,hb.eventually_le_const hc] with d hd hm hn
    exact (hd.2 hn).trans_lt hm
  · have h : c < α := by
      split at hα
      · have he : c = 1 := by linarith
        rw [he] at hα ⊢
        norm_num at hα
        exact hα
      · exact hα
    have h' := ha.mul ((tendsto_const_nhds (x := (1:ℝ))).max hb)
    rw [max_eq_right hc,one_mul] at h'
    filter_upwards [hu,h'.eventually_lt_const h] with d hd hm
    exact hd.1.trans_lt hm

theorem shifted_upper (k : ℕ → ℕ) (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hk : Tendsto (fun d => (k d : ℝ) / (d:ℝ)^(3/4:ℝ)) atTop (𝓝 c))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, (d:ℝ)^(3/4:ℝ) * ρ d (2*d+k d) ≤ 1/(2-c)+ε :=
  (profile_upper prime_supply k c hc hk (1/(2-c)+ε)
    (by rw [if_pos hc']; linarith)).mono fun _ hd => hd.le

/-- A uniform bound for every excess at most Γ d³ᐟ⁴. -/
theorem uniform_upper (Γ : ℝ) (hΓ : 0 < Γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop, ∀ k : ℕ, (k:ℝ) ≤ Γ*(d:ℝ)^(3/4:ℝ) →
      ρ d (2*d+k) ≤ C / (d:ℝ)^(3/4:ℝ) := by
  let k := fun d : ℕ => ⌈Γ * scale d⌉₊
  have hk : Tendsto (fun d => (k d : ℝ) / scale d) atTop (𝓝 Γ) := by
    have hu := (tendsto_const_nhds (x := Γ)).add (scale_top.const_div_atTop 1)
    rw [add_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with d hd
      exact (le_div_iff₀ (scale_pos hd)).mpr (Nat.le_ceil _)
    · filter_upwards [eventually_gt_atTop 0] with d hd
      have hp := scale_pos hd
      rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
      exact (Nat.ceil_lt_add_one (mul_nonneg hΓ.le hp.le)).le
  have hα : (if Γ ≤ 1 then 1/(2-Γ) else Γ) < 2+Γ := by
    split
    · rw [div_lt_iff₀ (by linarith)]
      nlinarith
    · linarith
  refine ⟨2+Γ,by positivity,?_⟩
  filter_upwards [profile_upper prime_supply k Γ hΓ.le hk _ hα, eventually_gt_atTop 0]
    with d hu hd
  intro n hn
  have hle : n ≤ k d := by
    exact_mod_cast hn.trans (show Γ * (d:ℝ)^(3/4:ℝ) ≤ (k d:ℝ) from Nat.le_ceil _)
  refine (rho_mono hd (by omega) (show 2*d+n ≤ 2*d+k d by omega)).trans ?_
  change ρ d (2*d+k d) ≤ (2+Γ)/scale d
  rw [le_div_iff₀ (scale_pos hd),mul_comm]
  exact hu.le

end SC.Affine
