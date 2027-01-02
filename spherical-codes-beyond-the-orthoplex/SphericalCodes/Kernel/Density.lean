import SphericalCodes.Kernel.Embed

/-!
# Approximation on equal partitions

For a continuous representative on the unit interval, left-endpoint
samples give uniformly accurate step functions. Density and contraction
give convergence on the whole Hilbert space, along every sequence of
orders going to infinity.
-/

noncomputable section
namespace SC.Kernel
open ContinuousLinearMap MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology

def cell {m : ℕ} (i : Fin m) := Ioc ((i:ℝ)/m) (((i:ℝ)+1)/m)

def step {m : ℕ} (u : Fin m → ℝ) : H :=
  ∑ i, u i • ind ((i:ℝ)/m) (((i:ℝ)+1)/m)

lemma cell_exists {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    ∃ i : Fin m, x ∈ cell i := by
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hx' := mul_pos hx.1 hp
  have ht := Nat.ceil_pos.mpr hx'
  have hu : ⌈x*m⌉₊ ≤ m := Nat.ceil_le.mpr (mul_le_of_le_one_left hp.le hx.2)
  let i : Fin m := ⟨⌈x*m⌉₊ - 1, by omega⟩
  have he : (i:ℝ)+1 = (⌈x*m⌉₊:ℝ) := by
    exact_mod_cast (show i.val+1 = ⌈x*m⌉₊ by unfold i; simp; omega)
  exact ⟨i,(div_lt_iff₀ hp).mpr (by linarith [Nat.ceil_lt_add_one hx'.le]),
    (le_div_iff₀ hp).mpr (he.symm ▸ Nat.le_ceil _)⟩

lemma cell_unique {m : ℕ} {i j : Fin m} {x : ℝ} (hi : x ∈ cell i) (hj : x ∈ cell j) :
    i = j := by
  have imp {a b : Fin m} (ha : x ∈ cell a) (hb : x ∈ cell b) : b ≤ a := by
    by_contra! h
    exact (not_le.mpr hb.1) (ha.2.trans
      (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)))
  exact le_antisymm (imp hj hi) (imp hi hj)

lemma step_values {m : ℕ} (u : Fin m → ℝ) :
    ∀ᵐ x ∂μ, ∀ i : Fin m, x ∈ cell i → (step u) x = u i := by
  let v := fun i : Fin m => ind ((i:ℝ)/m) (((i:ℝ)+1)/m)
  have hv : ∀ᵐ x ∂μ, ∀ i : Fin m, (u i • v i : H) x = (cell i).indicator (fun _ => u i) x := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [Lp.coeFn_smul (u i) (v i),indicatorConstLp_coeFn (p := 2)
      (hs := measurableSet_Ioc) (hμs := measure_ne_top μ (cell i)) (c := (1:ℝ))] with x hx hy
    change v i x = (cell i).indicator (fun _ => (1:ℝ)) x at hy
    rw [hx,Pi.smul_apply,hy]
    by_cases h : x ∈ cell i <;> simp [h]
  filter_upwards [hv,Lp.coeFn_fun_finsetSum Finset.univ (fun i => u i • v i)] with x hx hy
  intro i hi
  change (∑ i, u i • v i : H) x = _
  rw [hy]
  simp_rw [hx]
  rw [Finset.sum_eq_single i,indicator_of_mem hi]
  · exact fun j _ hj => indicator_of_notMem (fun h => hj (cell_unique h hi)) _
  · simp

lemma P_step {m : ℕ} (u : Fin m → ℝ) : P m (step u) = step u := by
  rw [step,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt))
  have h : ind ((i:ℝ)/m) (((i:ℝ)+1)/m) = (Real.sqrt m)⁻¹ • e m i := by
    rw [e,inv_smul_smul₀ hp.ne']
  rw [h,map_smul,map_smul,P_e]

lemma P_one {m : ℕ} (hm : 0 < m) : P m one = one := by
  have h : one = step (fun _ : Fin m => 1) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_const 2 μ (1:ℝ),step_values (fun _ : Fin m => 1),
      show ∀ᵐ x ∂μ, x ∈ Ioc (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioc] with x hx hy hz
    obtain ⟨i,hi⟩ := cell_exists hm hz
    exact hx.trans (hy i hi).symm
  rw [h,P_step]

lemma step_approx (f : BoundedContinuousFunction ℝ ℝ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∃ u : Fin m → ℝ,
      ‖BoundedContinuousFunction.toLp 2 μ ℝ f - step u‖ ≤ ε := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (s := Icc (0:ℝ) 1) f.continuous.continuousOn) ε he
  filter_upwards [eventually_gt_atTop 0,tendsto_one_div_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds hδ)] with m hm hm'
  let u := fun i : Fin m => f ((i:ℝ)/m)
  let F := BoundedContinuousFunction.toLp 2 μ ℝ f
  have hb : ∀ᵐ x ∂μ, ‖(F - step u : H) x‖ ≤ ε := by
    filter_upwards [Lp.coeFn_sub F (step u),step_values u,
      BoundedContinuousFunction.coeFn_toLp 2 μ ℝ f,
      show ∀ᵐ x ∂μ, x ∈ Ioc (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioc] with x hx hy hz ht
    obtain ⟨i,hi⟩ := cell_exists hm ht
    rw [hx,Pi.sub_apply,hy i hi,show F x = f x from hz,← dist_eq_norm]
    apply le_of_lt
    apply h x ⟨ht.1.le,ht.2⟩ _ ⟨by positivity,hi.1.le.trans ht.2⟩
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hi.1)]
    refine lt_of_le_of_lt ?_ hm'
    rw [sub_le_iff_le_add]
    simpa only [← add_div,add_comm (1:ℝ)] using hi.2
  refine ⟨u,?_⟩
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound he.le hb

theorem P_tendsto (x : H) : Tendsto (fun n => P n x) atTop (𝓝 x) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hε : 0 < ε/3 := by positivity
  obtain ⟨f,hf⟩ := (BoundedContinuousFunction.toLp_denseRange ℝ μ (p := 2) ℝ
    (by norm_num)).exists_dist_lt x hε
  filter_upwards [step_approx f (ε/3) hε] with n hn
  obtain ⟨u,hu⟩ := hn
  have hd : ‖x - step u‖ < ε := by
    rw [← dist_eq_norm]
    rw [← dist_eq_norm] at hu
    exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add_of_lt_of_le hf hu).trans (by linarith))
  rw [dist_comm,dist_eq_norm]
  have heq : x - P n x = (x - step u) - P n (x - step u) := by
    rw [map_sub,P_step]
    abel
  rw [heq]
  refine lt_of_le_of_lt ?_ hd
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sub_P_norm_sq]
  exact sub_le_self _ (sq_nonneg _)

end SC.Kernel
