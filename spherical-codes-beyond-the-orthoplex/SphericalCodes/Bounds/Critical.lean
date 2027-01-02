import SphericalCodes.Bounds.Transition
import SphericalCodes.Primes.Supply

/-! # The transition at excess proportional to √d -/
noncomputable section
namespace SC
open EndStatement Filter Asymptotics Finset
open scoped RealInnerProductSpace Topology

private lemma scaled_branch (k : ℕ) {d : ℕ} (hd : 0 < d) :
    Affine.scale d * branch d k = min (Real.sqrt ((k:ℝ) / Real.sqrt d / 2)) (1/2) := by
  have hs := Affine.scale_pos hd
  rw [branch,mul_min_of_nonneg _ _ hs.le]
  congr 1
  · rw [div_right_comm,Real.sqrt_div (by positivity : 0 ≤ (k:ℝ)/2),← mul_div_assoc,
      div_eq_div_iff (by positivity) (by positivity),mul_right_comm,scale_mul,mul_comm]
  · field_simp

private lemma critical_growing (k : ℕ → ℕ) {c : ℝ} (hg : Tendsto k atTop atTop)
    (hk : Tendsto (fun d => (k d:ℝ) / Real.sqrt d) atTop (𝓝 c)) :
    Tendsto (fun d => Affine.scale d * ρ d (2*d+k d)) atTop
      (𝓝 (min (Real.sqrt (c/2)) (1/2))) := by
  have ht : Tendsto (fun d => (k d:ℝ) / Affine.scale d) atTop (𝓝 0) := by
    refine (hk.div_atTop (Real.tendsto_sqrt_atTop.comp Affine.root_tendsto)).congr' ?_
    exact Eventually.of_forall fun d => by simp only [Affine.scale_eq,div_div,Function.comp_apply]
  have ho : (fun d => (k d:ℝ)) =o[atTop] Affine.scale := by
    apply isLittleO_iff.mpr
    intro ε hε
    filter_upwards [ht.eventually_lt_const hε,eventually_gt_atTop 0] with d h hd
    rw [Real.norm_eq_abs,Nat.abs_cast,Real.norm_eq_abs,abs_of_pos (Affine.scale_pos hd)]
    exact ((div_lt_iff₀ (Affine.scale_pos hd)).mp h).le
  have hp : ∀ᶠ d in atTop, branch d (k d) ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0,hg.eventually (eventually_gt_atTop 0)] with d hd h
    exact (branch_pos hd h).ne'
  have hr := (isEquivalent_iff_tendsto_one hp).mp (phase prime_supply k hg ho)
  have h := hr.mul ((hk.div_const 2).sqrt.min (tendsto_const_nhds (x := (1:ℝ)/2)))
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [hp,eventually_gt_atTop 0] with d hb hd
  rw [Pi.div_apply,← scaled_branch _ hd,mul_left_comm,div_mul_cancel₀ _ hb]

/-- Averaging the Gram matrix of the first d+1 labels suffices even at zero excess. -/
private lemma simplex_lower {d : ℕ} (hd : 0 < d) (k : ℕ) :
    -1 / (d:ℝ) ≤ ρ d (2*d+k) := by
  refine le_trans ?_ (rho_mono hd (n := d+1) (by omega) (by omega))
  let s := ρ d (d+1)
  obtain ⟨x,hx⟩ := feasible_rho hd (show 2 ≤ d+1 by omega)
  have hrow (i : Fin (d+1)) : (∑ j, ⟪x i,x j⟫) ≤ 1 + d*s := by
    calc
      _ ≤ ∑ j, (s + if i = j then 1-s else 0) := by
        refine sum_le_sum fun j _ => ?_
        by_cases hij : i = j
        · rw [if_pos hij,hij,hx.1]; linarith
        · rw [if_neg hij,add_zero]; exact hx.2 i j hij
      _ = _ := by simp [sum_add_distrib]; ring
  have h : 0 ≤ ⟪∑ i, x i,∑ i, x i⟫ := real_inner_self_nonneg
  rw [sum_inner] at h
  simp only [inner_sum] at h
  have hh := h.trans (sum_le_sum (s := univ) fun i _ => hrow i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  rw [div_le_iff₀ (by positivity : 0 < (d:ℝ))]
  change -1 ≤ s * d
  linarith only [nonneg_of_mul_nonneg_right hh (by positivity)]

/-- The display after Theorem 1.3. The limit also holds at c = 0, with
no positivity or divergence assumption on the integer excess. -/
theorem critical (k : ℕ → ℕ) {c : ℝ}
    (hk : Tendsto (fun d => (k d:ℝ) / Real.sqrt d) atTop (𝓝 c)) :
    Tendsto (fun d : ℕ => (d:ℝ)^((3:ℝ)/4) * ρ d (2*d+k d)) atTop
      (𝓝 (min (Real.sqrt (c/2)) (1/2))) := by
  have hc : 0 ≤ c := ge_of_tendsto hk (Eventually.of_forall fun _ => by positivity)
  rcases hc.eq_or_lt with rfl | hc
  · let t (d : ℕ) := Real.sqrt (Real.sqrt d)
    have ht : Tendsto t atTop atTop := Real.tendsto_sqrt_atTop.comp Affine.root_tendsto
    let j d := k d + ⌊t d⌋₊
    have hj : Tendsto j atTop atTop := by
      refine tendsto_atTop.mpr fun r => ?_
      filter_upwards [ht.eventually (eventually_ge_atTop (r:ℝ))] with d hd
      exact le_add_left (Nat.le_floor hd)
    have hsmall : Tendsto (fun d => (⌊t d⌋₊:ℝ) / Real.sqrt d) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ (ht.const_div_atTop 1)
      filter_upwards [eventually_gt_atTop 0] with d hd
      refine (div_le_div_of_nonneg_right (Nat.floor_le (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)).trans_eq ?_
      rw [div_eq_div_iff (by positivity) (by unfold t; positivity),one_mul]
      exact Real.mul_self_sqrt (Real.sqrt_nonneg _)
    have hr : Tendsto (fun d => (j d:ℝ) / Real.sqrt d) atTop (𝓝 0) := by
      simpa only [j,Nat.cast_add,add_div,add_zero] using hk.add hsmall
    have hu := critical_growing j hj hr
    have hl := Affine.scale_small.neg
    norm_num at hu hl ⊢
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with d hd
      simpa only [Affine.scale,← mul_div_assoc,mul_neg,mul_one,neg_div] using
        mul_le_mul_of_nonneg_left (simplex_lower hd (k d)) (Affine.scale_pos hd).le
    · filter_upwards [eventually_gt_atTop 0] with d hd
      exact mul_le_mul_of_nonneg_left (rho_mono hd (by omega) (by unfold j; omega))
        (Affine.scale_pos hd).le
  · have hg : Tendsto (fun d => (k d:ℝ)) atTop atTop := by
      refine (hk.pos_mul_atTop hc Affine.root_tendsto).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with d hd
      exact div_mul_cancel₀ _ (by positivity)
    refine critical_growing k (tendsto_atTop.mpr fun r => ?_) hk
    filter_upwards [hg.eventually (eventually_ge_atTop (r:ℝ))] with d hd
    exact_mod_cast hd

end SC
