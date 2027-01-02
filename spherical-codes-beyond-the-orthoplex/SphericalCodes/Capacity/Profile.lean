import SphericalCodes.Capacity.Boundary
import SphericalCodes.Capacity.Inverse
import SphericalCodes.Growth.Boundary
import SphericalCodes.Affine.Theorems

/-! # The limiting interval at the boundary and the three capacity regimes -/

noncomputable section
namespace SC.Capacity
open EndStatement Filter Asymptotics Real
open scoped Topology
open SC.Affine (scale scale_top scale_eq scale_pos PrimeSupply)

theorem profile (prime_supply : PrimeSupply) (k : ℕ → ℕ) (c : ℝ) (hc : 0 < c)
    (hk : Tendsto (fun d => (k d : ℝ) / (d:ℝ)^((3:ℝ)/4)) atTop (𝓝 c)) :
    let u := fun d : ℕ => (d:ℝ)^((3:ℝ)/4) * ρ d (2*d+k d)
    boundary c ≤ liminf u atTop ∧ liminf u atTop ≤ limsup u atTop ∧
      limsup u atTop ≤ (if c ≤ 1 then 1/(2-c) else c) := by
  let r := if c ≤ 1 then 1/(2-c) else c
  intro u
  have hlo (a : ℝ) (ha : 0 < a) (ha' : a < boundary c) :
      ∀ᶠ d in atTop, a < u d :=
    Growth.boundary_lower c a hc ha (below_boundary ha.le ha') k hk
  have hhi (a : ℝ) (ha : r < a) : ∀ᶠ d in atTop, u d < a :=
    Affine.profile_upper prime_supply k c hc.le hk a ha
  have hb := boundary_gt hc
  have hl : IsBoundedUnder (· ≥ ·) atTop u :=
    isBoundedUnder_of_eventually_ge ((hlo _ (by norm_num) hb).mono fun _ h => h.le)
  have hu : IsBoundedUnder (· ≤ ·) atTop u :=
    isBoundedUnder_of_eventually_le ((hhi (r+1) (by linarith)).mono fun _ h => h.le)
  refine ⟨?_, liminf_le_limsup hu hl, ?_⟩
  · by_contra! h
    obtain ⟨a,h1,h2⟩ := exists_between (max_lt h hb)
    have h3 : a ≤ liminf u atTop := le_liminf_of_le hu.isCoboundedUnder_ge
      ((hlo a (by linarith [le_max_right (liminf u atTop) (1/2)]) h2).mono fun _ ha => ha.le)
    exact (lt_of_le_of_lt (le_max_left _ _) h1).not_ge h3
  · change limsup u atTop ≤ r
    by_contra! h
    obtain ⟨a,h1,h2⟩ := exists_between h
    exact h2.not_ge (limsup_le_of_le hl.isCoboundedUnder_le
      ((hhi a h1).mono fun _ ha => ha.le))

private theorem ceil_scale {c : ℝ} (hc : 0 < c) :
    Tendsto (fun d : ℕ => (⌈c * scale d⌉₊:ℝ) / scale d) atTop (𝓝 c) := by
  have hu := (tendsto_const_nhds (x := c)).add (scale_top.const_div_atTop 1)
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with d hd
    exact (le_div_iff₀ (scale_pos hd)).mpr (Nat.le_ceil _)
  · filter_upwards [eventually_gt_atTop 0] with d hd
    rw [div_le_iff₀ (scale_pos hd), add_mul, div_mul_cancel₀ _ (scale_pos hd).ne']
    exact (Nat.ceil_lt_add_one (mul_nonneg hc.le (scale_pos hd).le)).le

private theorem small_at {α c : ℝ} (ha : 0 < α) (hc : 0 < c)
    (h : ¬(2*c ≤ (2*α)^3 ∧ 2 ≤ (2*α)^4 + ((2*α)^3 - 2*c)^((4:ℝ)/3))) :
    ∀ᶠ d in atTop, (excess d (α / scale d):ℝ) < c * scale d := by
  have he := Growth.boundary_lower c α hc ha h (fun d => ⌈c * scale d⌉₊) (ceil_scale hc)
  filter_upwards [eventually_gt_atTop 0, scale_top.eventually (eventually_gt_atTop α),he]
    with d hd hs hρ
  have ht := scale_pos hd
  rw [← Nat.lt_ceil,excess_lt_iff hd (by positivity) ((div_lt_one ht).mpr hs),div_lt_iff₀' ht]
  exact hρ

private theorem large_at (prime_supply : PrimeSupply) {α c : ℝ} (ha : 0 < α) (hc : 0 < c)
    (h : (if c ≤ 1 then 1/(2-c) else c) < α) :
    ∀ᶠ d in atTop, c * scale d ≤ (excess d (α / scale d):ℝ) := by
  have he := Affine.profile_upper prime_supply (fun d => ⌈c * scale d⌉₊) c hc.le (ceil_scale hc) α h
  filter_upwards [eventually_gt_atTop 0, scale_top.eventually (eventually_gt_atTop α),he]
    with d hd hs hρ
  have ht := scale_pos hd
  rw [← Nat.ceil_le,le_excess_iff_rho hd (by positivity) ((div_lt_one ht).mpr hs),le_div_iff₀' ht]
  exact hρ.le

private theorem scale_product {d : ℕ} (hd : 0 < d) (α : ℝ) :
    (d:ℝ) * (α / scale d) = α * √(√(d:ℝ)) := by
  rw [← mul_div_assoc, div_eq_iff (scale_pos hd).ne', scale_eq]
  have hr := Real.mul_self_sqrt (Real.sqrt_nonneg (d:ℝ))
  rw [mul_assoc α, mul_left_comm (√(√(d:ℝ))), hr, Real.mul_self_sqrt (by positivity)]
  ring

private theorem scale_growth {α : ℝ} (ha : 0 < α) :
    Tendsto (fun d : ℕ => (d:ℝ) * (α / scale d)) atTop atTop := by
  refine ((Real.tendsto_sqrt_atTop.comp SC.Affine.root_tendsto).const_mul_atTop ha).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with d hd
  exact (scale_product hd α).symm

private theorem at_scale (α : ℝ) : ∀ᶠ d in atTop, scale d * (α / scale d) ≤ α := by
  filter_upwards [eventually_gt_atTop 0] with d hd
  rw [mul_div_cancel₀ _ (scale_pos hd).ne']

theorem below (prime_supply : PrimeSupply) (α : ℝ) (ha : 0 < α) (ha' : α < 1/2) :
    (fun d : ℕ => (excess d (α / (d:ℝ)^((3:ℝ)/4)):ℝ)) ~[atTop]
      (fun d : ℕ => 2 * α^2 * √(d:ℝ)) := by
  refine (inverse_slow prime_supply (fun d => α / scale d) (scale_growth ha)
    ⟨α, ha', at_scale α⟩).congr_right ?_
  filter_upwards [eventually_gt_atTop 0] with d hd
  rw [scale_product hd, mul_pow, sq_sqrt (sqrt_nonneg _), mul_assoc]

theorem critical (prime_supply : PrimeSupply) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, (1/2-ε) * √(d:ℝ) ≤
      (excess d ((1/2) / (d:ℝ)^((3:ℝ)/4)):ℝ)) ∧
    (fun d : ℕ => (excess d ((1/2) / (d:ℝ)^((3:ℝ)/4)):ℝ)) =o[atTop]
      (fun d : ℕ => (d:ℝ)^((3:ℝ)/4)) := by
  constructor
  · intro ε hε
    let η := min (1/4) (ε/2)
    have he : 0 < η := by unfold η; positivity
    have hh := inverse_lower prime_supply (fun d => (1/2) / scale d)
      (scale_growth (by norm_num)) ((at_scale (1/2)).mono fun _ h => by linarith) η he
      (min_le_left _ _)
    filter_upwards [eventually_gt_atTop 0,hh] with d hd h
    rw [scale_product hd, mul_pow, sq_sqrt (sqrt_nonneg _)] at h
    refine le_trans ?_ h
    linarith only [mul_le_mul_of_nonneg_right (show η ≤ ε/2 from min_le_right _ _)
      (sqrt_nonneg (d:ℝ)), mul_nonneg hε.le (sqrt_nonneg (d:ℝ))]
  apply IsLittleO.of_bound
  intro c hc
  filter_upwards [small_at (by norm_num) hc (below_boundary (by norm_num) (boundary_gt hc))]
    with d hd
  change ‖(excess d ((1/2) / scale d):ℝ)‖ ≤ c * ‖scale d‖
  simpa only [Real.norm_eq_abs,Nat.abs_cast,abs_of_nonneg
    (show 0 ≤ scale d by unfold scale; positivity)] using hd.le

theorem above (prime_supply : PrimeSupply) (α : ℝ) (ha : 1/2 < α) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      c * (d:ℝ)^((3:ℝ)/4) ≤ (excess d (α / (d:ℝ)^((3:ℝ)/4)):ℝ) ∧
      (excess d (α / (d:ℝ)^((3:ℝ)/4)):ℝ) ≤ C * (d:ℝ)^((3:ℝ)/4) := by
  have hp : 0 < α := by linarith
  let c := 1 - (1/2) / α
  have hc : 0 < c := sub_pos.mpr ((div_lt_one hp).mpr ha)
  have h1 : c ≤ 1 := sub_le_self _ (by positivity)
  have ht : (if c ≤ 1 then 1/(2-c) else c) < α := by
    rw [if_pos h1, div_lt_iff₀ (by linarith : 0 < 2-c)]
    unfold c
    field_simp
    linarith
  let C := 4 * α^3 + 1
  have hC : 0 < C := by unfold C; positivity
  have hh := small_at hp hC (fun h => by unfold C at h; linarith only [h.1])
  refine ⟨c,C,hc,hC,?_⟩
  exact (large_at prime_supply hp hc ht).and (hh.mono fun _ h => h.le)

end SC.Capacity
