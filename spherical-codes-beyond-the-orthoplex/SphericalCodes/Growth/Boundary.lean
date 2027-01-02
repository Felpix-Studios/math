import SphericalCodes.Growth.Lower

/-!
# The boundary at excess comparable with d^(3/4)

A fixed trial ceiling α / d^(3/4) is eventually impossible if either
the cubic or the fourth moment condition in Section 12 fails.
-/

noncomputable section
namespace SC.Growth
open EndStatement Filter Real Topology

private def top (α : ℝ) (d k : ℕ) : ℝ :=
  let s := α / scale d ^ 6
  (1 + ((2*d+k:ℕ):ℝ)*(s/(1-s))) / scale d ^ 2

private lemma top_limit {k : ℕ → ℕ} {c : ℝ}
    (hk : Tendsto (fun d => (k d:ℝ)/scale d ^ 6) atTop (𝓝 c)) (α : ℝ) :
    Tendsto (fun d => top α d (k d)) atTop (𝓝 (2*α)) := by
  have h2 : Tendsto (fun d => scale d ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp scale_top
  have h6 : Tendsto (fun d => scale d ^ 6) atTop atTop :=
    (tendsto_pow_atTop (by decide : (6:ℕ) ≠ 0)).comp scale_top
  have hl := (h2.const_div_atTop 1).add
    (((tendsto_const_nhds (x := (2:ℝ))).add (hk.div_atTop h2)).mul
      ((tendsto_const_nhds (x := α)).div
        ((tendsto_const_nhds (x := (1:ℝ))).sub (h6.const_div_atTop α)) (by norm_num)))
  simp only [add_zero, sub_zero, div_one, zero_add] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 0, (h6.const_div_atTop α).eventually_lt_const
    (by norm_num : (0:ℝ) < 1)] with d hd hs
  have ht := scale_pos hd
  have hn : 1 - α / scale d ^ 6 ≠ 0 := (sub_pos.mpr hs).ne'
  have hnn : scale d ^ 6 - α ≠ 0 := (sub_pos.mpr ((div_lt_iff₀ (by positivity)).mp hs
    |>.trans_le (by rw [one_mul]))).ne'
  simp only [Pi.div_apply,top,Nat.cast_add,
    Nat.cast_mul,Nat.cast_ofNat]
  rw [← scale_eight d]
  field_simp

private lemma boundary_test {d k : ℕ} {α γ : ℝ} {x : Fin (2*d+k) → Space d}
    (hd : 0 < d) (h : Code x (α/scale d^6)) (ha : 0 < α) (hs : α/scale d^6 < 1)
    (hg : γ ≤ 1) (h4 : top α d k ^ 4 +
      (top α d k ^ 3 - 2*((k:ℝ)/scale d^6))^((4:ℝ)/3) ≤ 2*(1-γ)) :
    ∃ B, Below (2*d+k) k (α/scale d^6) B γ := by
  let T := scale d
  let s := α/T^6
  let L := 1 + ((2*d+k:ℕ):ℝ)*(s/(1-s))
  have ht : 0 < T := scale_pos hd
  have hp : 0 < s := by unfold s; positivity
  have h3 : 2*k ≤ L^3 := cube_budget h hp hs rfl
  have h0 : 0 ≤ L^3-2*k := sub_nonneg.mpr h3
  let v := top α d k ^ 3 - 2*((k:ℝ)/T^6)
  have hl : top α d k * T^2 = L := div_mul_cancel₀ _ (by positivity : T^2 ≠ 0)
  have hv : v*T^6 = L^3 - 2*k := by
    unfold v
    rw [sub_mul,mul_assoc (2:ℝ) ((k:ℝ)/T^6),div_mul_cancel₀ _ (by positivity)]
    linarith only [congrArg (fun z => z^3) hl]
  have hv0 : 0 ≤ v := nonneg_of_mul_nonneg_left (by rw [hv]; exact h0)
    (by positivity : 0 < T^6)
  refine ⟨v^((1:ℝ)/3)*T^2, mul_nonneg (Real.rpow_nonneg hv0 _) (sq_nonneg _),?_,?_⟩
  · rw [mul_pow,← Real.rpow_mul_natCast hv0,show (1:ℝ)/3*(3:ℕ) = 1 by norm_num,
      Real.rpow_one,← pow_mul]
    exact hv.ge
  · rw [mul_pow,← Real.rpow_mul_natCast hv0,show (1:ℝ)/3*(4:ℕ) = 4/3 by norm_num,
      ← pow_mul]
    have hn : 2*T^8 ≤ ((2*d+k:ℕ):ℝ) := by
      rw [show T^8 = (d:ℝ) from scale_eight d]
      exact_mod_cast (Nat.le_add_right (2*d) k)
    change top α d k ^ 4 + v^((4:ℝ)/3) ≤ _ at h4
    change L^4 + _ ≤ _
    rw [← hl]
    linarith only [mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ T^8),
      mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hg)]

private lemma rank_failure {d k : ℕ} {α : ℝ} (hd : 0 < d) (ha : 0 < α)
    (hsmall : 8*α^2 / scale d ^ 2 < (k:ℝ)/scale d ^ 6) :
    ¬ ((1-1/2)*√(↑((k+1)/2 : ℕ) : ℝ) ≤ d*(α/scale d ^ 6)) := by
  have ht := scale_pos hd
  have h1 : (d:ℝ)*(α/scale d^6) = α*scale d^2 := by
    rw [← scale_eight d]
    field_simp
  rw [h1]
  intro h
  have h2 : √(↑((k+1)/2 : ℕ) : ℝ) ≤ 2*α*scale d^2 := by linarith
  have h3 := (Real.sqrt_le_iff.mp h2).2
  have h4 : (k:ℝ) ≤ 2*(↑((k+1)/2 : ℕ) : ℝ) := by
    exact_mod_cast (show k ≤ 2*((k+1)/2) by omega)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hsmall
  linarith only [hsmall,mul_le_mul_of_nonneg_right h3 (sq_nonneg (scale d)),
    mul_le_mul_of_nonneg_right h4 (sq_nonneg (scale d))]

private lemma top_cube {d k : ℕ} {α : ℝ} {x : Fin (2*d+k) → Space d}
    (hd : 0 < d) (h : Code x (α/scale d^6)) (ha : 0 < α) (hs : α/scale d^6 < 1) :
    2*((k:ℝ)/scale d^6) ≤ top α d k ^ 3 := by
  have ht := scale_pos hd
  have hc := cube_budget h (by positivity) hs rfl
  unfold top
  dsimp only
  rw [div_pow,← pow_mul,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hc (by positivity)

/-- The trial coefficient α is strictly below the optimal coefficient
eventually if it fails either condition defining b(c). -/
theorem boundary_lower (c α : ℝ) (hc : 0<c) (ha : 0<α)
    (hf : ¬(2*c ≤ (2*α)^3 ∧ 2 ≤ (2*α)^4+((2*α)^3-2*c)^((4:ℝ)/3)))
    (k : ℕ→ℕ)
    (hk : Tendsto (fun d => (k d : ℝ) / (d:ℝ)^((3:ℝ)/4)) atTop (𝓝 c)) :
    ∀ᶠ d : ℕ in atTop, α < (d:ℝ)^((3:ℝ)/4) * ρ d (2*d+k d) := by
  have hk' : Tendsto (fun d => (k d : ℝ) / scale d ^ 6) atTop (𝓝 c) := by
    simpa only [scale_six] using hk
  have hl := top_limit hk' α
  have ht6 : Tendsto (fun d => scale d ^ 6) atTop atTop :=
    (tendsto_pow_atTop (by decide : (6:ℕ) ≠ 0)).comp scale_top
  have ht2 : Tendsto (fun d => scale d ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp scale_top
  have hs := (ht6.const_div_atTop α).eventually_lt_const (by norm_num : (0:ℝ) < 1)
  have htrial : ∀ᶠ d in atTop, ¬ Feasible d (2*d+k d) (α/scale d^6) := by
    have hkc := (tendsto_const_nhds (x := (2:ℝ))).mul hk'
    by_cases h3 : 2*c ≤ (2*α)^3
    · let r := (2*α)^4+((2*α)^3-2*c)^((4:ℝ)/3)
      have hr : r < 2 := lt_of_not_ge fun h => hf ⟨h3,h⟩
      have hr' : 0 ≤ r := add_nonneg (by positivity) (Real.rpow_nonneg (sub_nonneg.mpr h3) _)
      let γ := (2-r)/4
      have hg : 0 < γ := by unfold γ; linarith
      have hg' : γ ≤ 1 := by unfold γ; linarith
      have h4 := ((hl.pow 4).add (((hl.pow 3).sub hkc).rpow_const
        (Or.inr (by norm_num : (0:ℝ) ≤ 4/3)))).eventually_lt_const
        (show r < 2*(1-γ) by unfold γ; linarith)
      obtain ⟨T₀,h₀⟩ := rank_below γ (1/2) hg hg' (by norm_num)
      have hsmall := (ht2.const_div_atTop (8*α^2)).eventually_lt hk' hc
      filter_upwards [eventually_gt_atTop 0,hs,h4,hsmall,
        scale_top.eventually (eventually_ge_atTop T₀)] with d hd hs' h4' hsm ht
      rintro ⟨x,hx⟩
      have ht' := scale_pos hd
      have hkd : 1 ≤ k d := by
        by_contra! hn
        rw [show k d = 0 by omega, Nat.cast_zero,zero_div] at hsm
        exact (not_lt_of_ge (by positivity)) hsm
      obtain ⟨B,hB⟩ := boundary_test hd hx ha hs' hg' h4'.le
      exact rank_failure hd ha hsm (h₀ hx (by positivity) hs' hkd rfl (scale_eight d) ht hB)
    · have hlt := (hl.pow 3).eventually_lt hkc (lt_of_not_ge h3)
      filter_upwards [eventually_gt_atTop 0,hs,hlt] with d hd hs' hlt'
      rintro ⟨x,hx⟩
      exact (not_lt_of_ge (top_cube hd hx ha hs')) hlt'
  filter_upwards [eventually_gt_atTop 0,htrial] with d hd ht
  have ht' := scale_pos hd
  rw [← scale_six,← div_lt_iff₀' (by positivity)]
  by_contra! hbad
  obtain ⟨x,hx⟩ := feasible_rho hd (by omega : 2 ≤ 2*d+k d)
  exact ht ⟨x,code_mono hx hbad⟩

end SC.Growth
