import SphericalCodes.Growth.Sequences

/-! # The normalized transition parameter -/

noncomputable section
namespace SC.Growth
open EndStatement Filter Asymptotics Real
open scoped Topology

private lemma normalized_psi {d n k : ℕ} {s : ℝ} {x : Fin n → Space d}
    (hd : 0 < d) (hx : Code x s) (hs : 0 < s) (hs' : s < 1) (hn : n = 2*d+k) :
    let L := 1+n*(s/(1-s))
    let u := L/scale d^2
    psi n k s = (u^4 + (u^3-2*(k/scale d^6))^((4:ℝ)/3)) / (n/(d:ℝ)) := by
  let L := 1+n*(s/(1-s))
  have ht := scale_pos hd
  have h0 : 0 ≤ L^3-2*k := sub_nonneg.mpr (cube_budget hx hs hs' hn)
  have h8 : (scale d^6)^((4:ℝ)/3) = scale d^8 := by
    rw [← Real.rpow_natCast_mul ht.le,show ((6:ℕ):ℝ)*(4/3) = ↑(8:ℕ) by norm_num,
      Real.rpow_natCast]
  change (L^4 + (L^3-2*k)^((4:ℝ)/3))/n = ((L/scale d^2)^4 +
    ((L/scale d^2)^3-2*(k/scale d^6))^((4:ℝ)/3))/(n/(d:ℝ))
  rw [div_pow,div_pow,← pow_mul,← pow_mul,← mul_div_assoc,← sub_div,
    Real.div_rpow h0 (by positivity),h8,← add_div,scale_eight,div_div_div_cancel_right₀ (by positivity)]

/-- At excess little-o of d^(3/4), a normalized ceiling tending to α
makes the fourth-moment parameter tend to 16 α⁴. -/
theorem psi_limit {d k : ℕ → ℕ} {s : ℕ → ℝ} {α : ℝ}
    (hd : Tendsto d atTop atTop)
    (h : ∀ᶠ i in atTop, 0 < s i ∧ s i < 1 ∧ Feasible (d i) (2*d i+k i) (s i))
    (hk : (fun i => (k i:ℝ)) =o[atTop] (fun i => largeScale (d i)))
    (ha : Tendsto (fun i => s i * largeScale (d i)) atTop (𝓝 α)) :
    Tendsto (fun i => psi (2*d i+k i) (k i) (s i)) atTop (𝓝 (16*α^4)) := by
  let n i := 2*d i+k i
  have ht := scale_top.comp hd
  have ht2 : Tendsto (fun i => scale (d i)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp ht
  have ht6 : Tendsto (fun i => scale (d i)^6) atTop atTop :=
    (tendsto_pow_atTop (by decide : (6:ℕ) ≠ 0)).comp ht
  have hd' := hd.eventually (eventually_gt_atTop 0)
  have hk' := hk.tendsto_div_nhds_zero
  simp only [largeScale,← scale_six] at hk' ha
  have hs : Tendsto s atTop (𝓝 0) := by
    refine (ha.div_atTop ht6).congr' ?_
    filter_upwards [hd'] with i hi
    exact mul_div_cancel_right₀ _ (by have := scale_pos hi; positivity)
  have hα : 0 ≤ α := ge_of_tendsto ha (h.mono fun _ hi => mul_nonneg hi.1.le (by positivity))
  have hn : Tendsto (fun i => (n i:ℝ)/d i) atTop (𝓝 2) := by
    have hh := (hk'.div_atTop ht2).const_add 2
    rw [add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hd'] with i hi
    have := scale_pos hi
    simp only [n,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,← scale_eight (d i)]
    field_simp
  let u i := (1+(n i:ℝ)*(s i/(1-s i)))/scale (d i)^2
  have hu : Tendsto u atTop (𝓝 (2*α)) := by
    have hh := (ht2.const_div_atTop 1).add ((hn.mul ha).div (hs.const_sub 1) (by norm_num))
    rw [sub_zero,div_one,zero_add] at hh
    refine hh.congr' ?_
    filter_upwards [hd',h] with i hi hi'
    have := scale_pos hi
    have ht' := sub_pos.mpr hi'.2.1
    unfold u
    rw [Pi.div_apply,← scale_eight (d i)]
    field_simp
  have hh := ((hu.pow 4).add (((hu.pow 3).sub (hk'.const_mul 2)).rpow_const
    (Or.inr (by norm_num : (0:ℝ) ≤ 4/3)))).div hn (by norm_num)
  rw [mul_zero,sub_zero,← Real.rpow_natCast_mul (by positivity),
    show ((3:ℕ):ℝ)*(4/3) = ↑(4:ℕ) by norm_num,Real.rpow_natCast,
    show ((2*α)^4+(2*α)^4)/2 = 16*α^4 by ring] at hh
  refine hh.congr' ?_
  filter_upwards [hd',h] with i hi hi'
  obtain ⟨hs,hs',x,hx⟩ := hi'
  exact (normalized_psi hi hx hs hs' rfl).symm

end SC.Growth
