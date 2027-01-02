import SphericalCodes.Sampling.Defs

/-! # Concentration uniform in two sampled endpoints

Use two independent samples. For each pair, keep the endpoints from the first
sample and take all other coordinates from the second. This preserves the law
even when the endpoints coincide. Restoring the two discarded coordinates of
the second sample changes its sum by at most four times the uniform bound. -/

noncomputable section
namespace SC.Sampling
open SC.Kernel MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

variable {n : ℕ} {C ε : ℝ}

private def splice (i j : Fin n) (x : (Fin n → ℝ) × (Fin n → ℝ)) (k : Fin n) : ℝ :=
  if k = i ∨ k = j then x.1 k else x.2 k

private theorem splice_preserving (i j : Fin n) :
    MeasurePreserving (splice i j) ((law n).prod (law n)) (law n) := by
  let pick (k : Fin n) (z : ℝ × ℝ) := if k = i ∨ k = j then z.1 else z.2
  have hp (k : Fin n) : MeasurePreserving (pick k) (μ.prod μ) μ := by
    by_cases h : k = i ∨ k = j
    · simpa [pick, h] using (measurePreserving_fst (μ := μ) (ν := μ))
    · simpa [pick, h] using (measurePreserving_snd (μ := μ) (ν := μ))
  exact (measurePreserving_pi _ _ hp).comp
    ((measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun _ => μ) (fun _ => μ)).symm _)

private theorem sum_tail (f : ℝ → ℝ) (hf : Measurable f) (hb : ∀ t, |f t| ≤ C)
    (hC : 0 < C) (he : 0 < ε) (hn : 0 < (n : ℝ)) :
    law n {y | ε * n / 2 ≤ |∑ k, (f (y k) - ∫ t, f t ∂μ)|} ≤
      ENNReal.ofReal (2 * Real.exp (-(ε^2 / (8 * C^2)) * n)) := by
  let g := fun x => f x - ∫ t, f t ∂μ
  let c := (‖C - -C‖₊ / 2) ^ 2
  have hc : (c : ℝ) = C ^ 2 := by
    simp [c, Real.norm_eq_abs, div_pow]
    ring
  have h₀ : HasSubgaussianMGF g c μ :=
    hasSubgaussianMGF_of_mem_Icc hf.aemeasurable (ae_of_all _ fun t => abs_le.mp (hb t))
  have h₁ (i : Fin n) : HasSubgaussianMGF (fun y => g (y i)) c (law n) := by
    have hp := measurePreserving_eval (fun _ : Fin n => μ) i
    exact HasSubgaussianMGF.of_map (X := g) hp.measurable.aemeasurable (hp.map_eq.symm ▸ h₀)
  let S (y : Fin n → ℝ) := ∑ k, g (y k)
  have hi : iIndepFun (fun (k : Fin n) (y : Fin n → ℝ) => g (y k)) (law n) :=
    iIndepFun_pi (μ := fun _ => μ) (X := fun _ : Fin n => g) (fun _ => h₀.aemeasurable)
  have hs : HasSubgaussianMGF S (n * c) (law n) := by
    simpa [S, nsmul_eq_mul] using
      HasSubgaussianMGF.sum_of_iIndepFun hi (c := fun _ => c)
        (s := Finset.univ) (fun i _ => h₁ i)
  have ha : 0 ≤ ε * n / 2 := by positivity
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2
  have hx : -(ε * (n : ℝ) / 2) ^ 2 / (2 * ((n * c : ℝ≥0) : ℝ)) =
      -(ε ^ 2 / (8 * C ^ 2)) * n := by
    rw [NNReal.coe_mul, NNReal.coe_natCast, hc]
    field_simp
    ring
  rw [← hx, two_mul]
  refine le_trans (measureReal_mono (s₂ :=
    {y | ε * n / 2 ≤ S y} ∪ {y | ε * n / 2 ≤ (-S) y}) ?_)
    ((measureReal_union_le _ _).trans (add_le_add (hs.measure_ge_le ha) (hs.neg.measure_ge_le ha)))
  intro y h
  change ε * n / 2 ≤ |S y| at h
  exact le_abs.mp h

private theorem splice_diff (f : ℝ → ℝ) (hb : ∀ t, |f t| ≤ C)
    (i j : Fin n) (u y : Fin n → ℝ) :
    |(∑ k, f (splice i j (u, y) k)) - ∑ k, f (y k)| ≤ 4 * C := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k : Fin n, ((if k = i then 2 * C else 0) + (if k = j then 2 * C else 0)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hd : |f (u k) - f (y k)| ≤ 2 * C := by
        simpa [two_mul] using (abs_sub _ _).trans (add_le_add (hb (u k)) (hb (y k)))
      unfold splice
      split_ifs <;> grind [abs_zero]
    _ = 4 * C := by simp [Finset.sum_add_distrib]; ring

private def bad (b : ℝ → ℝ → ℝ → ℝ) (ε : ℝ) (i j : Fin n) : Set (Fin n → ℝ) :=
  {x | ε ≤ |(1 / (n : ℝ)) * (∑ k, b (x i) (x j) (x k)) - ∫ t, b (x i) (x j) t ∂μ|}

section
variable (b : ℝ → ℝ → ℝ → ℝ)
  (hb : Measurable (fun z : ℝ × ℝ × ℝ => b z.1 z.2.1 z.2.2))
include hb

private theorem bad_measurable (i j : Fin n) : MeasurableSet (bad b ε i j) := by
  have hs : Measurable (fun x : Fin n → ℝ => ∑ k, b (x i) (x j) (x k)) :=
    Finset.measurable_sum _ fun k _ => hb.comp
      (show Measurable (fun x : Fin n → ℝ => (x i, x j, x k)) by fun_prop)
  have hm : Measurable (fun x : Fin n → ℝ => ∫ t, b (x i) (x j) t ∂μ) := by
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    exact (hb.comp (show Measurable
      (fun p : (Fin n → ℝ) × ℝ => (p.1 i, p.1 j, p.2)) by fun_prop)).stronglyMeasurable
  exact measurableSet_le measurable_const (((measurable_const.mul hs).sub hm).abs)

private theorem pair_tail (h : ∀ x y t, |b x y t| ≤ C) (hC : 0 < C) (he : 0 < ε)
    (hn : 0 < (n : ℝ)) (hd : 4 * C ≤ ε * n / 2) (i j : Fin n) :
    law n (bad b ε i j) ≤ ENNReal.ofReal (2 * Real.exp (-(ε^2 / (8 * C^2)) * n)) := by
  have hp := splice_preserving i j
  have hm := bad_measurable (ε := ε) b hb i j
  rw [← hp.measure_preimage hm.nullMeasurableSet, Measure.prod_apply (hp.measurable hm)]
  refine le_trans (lintegral_mono (g := fun _ => ENNReal.ofReal
    (2 * Real.exp (-(ε^2 / (8 * C^2)) * n))) ?_) (by simp)
  intro u
  let f := b (u i) (u j)
  have hf : Measurable f := hb.comp (measurable_const.prodMk
    (measurable_const.prodMk measurable_id))
  refine le_trans (measure_mono ?_) (sum_tail f hf (h _ _) hC he hn)
  intro y hy
  let z := splice i j (u, y)
  have zi : z i = u i := by simp [z, splice]
  have zj : z j = u j := by simp [z, splice]
  change ε ≤ |(1 / (n : ℝ)) * (∑ k, b (z i) (z j) (z k)) - ∫ t, b (z i) (z j) t ∂μ| at hy
  rw [zi, zj] at hy
  let m := ∫ t, f t ∂μ
  change ε ≤ |(1 / (n : ℝ)) * (∑ k, f (z k)) - m| at hy
  have hx := mul_le_mul_of_nonneg_left hy hn.le
  rw [← abs_of_pos hn, ← abs_mul, abs_of_pos hn] at hx
  rw [mul_sub, ← mul_assoc, mul_one_div_cancel hn.ne', one_mul] at hx
  change ε * n / 2 ≤ |∑ k, (f (y k) - m)|
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hdiff : |(∑ k, f (z k)) - ∑ k, f (y k)| ≤ 4 * C :=
    splice_diff f (h _ _) i j u y
  linarith [abs_sub_le (∑ k, f (z k)) (∑ k, f (y k)) (n * m)]

end

/-- Uniform convergence of the empirical integral with two sampled parameters.
Both endpoints may agree, and the sum runs over all labels, including both endpoints. -/
theorem uniform (b : ℝ → ℝ → ℝ → ℝ)
    (hb : Measurable (fun z : ℝ × ℝ × ℝ => b z.1 z.2.1 z.2.2))
    {C : ℝ} (hC : ∀ x y t, |b x y t| ≤ C) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n : ℕ => law n {x | ∃ i j : Fin n, ε ≤
      |(1 / (n : ℝ)) * (∑ k, b (x i) (x j) (x k)) - ∫ t, b (x i) (x j) t ∂μ|})
      atTop (𝓝 0) := by
  let D := |C| + 1
  have hD : 0 < D := by unfold D; positivity
  have h : ∀ x y t, |b x y t| ≤ D := fun x y t =>
    (hC x y t).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  let a := ε ^ 2 / (8 * D ^ 2)
  have ha : 0 < a := by unfold a; positivity
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * ((n : ℝ)^2 * Real.exp (-a * n))))
      atTop (𝓝 0) := by
    have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 a ha).comp hnat
    simpa [Function.comp_def, Real.rpow_two] using ENNReal.tendsto_ofReal (ht.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hnat.eventually (eventually_gt_atTop 0),
    hnat.eventually (eventually_ge_atTop (8 * D / ε))] with n hn hd
  have hd' : 4 * D ≤ ε * n / 2 := by linarith [(div_le_iff₀ he).mp hd]
  rw [show {x : Fin n → ℝ | ∃ i j : Fin n, ε ≤
      |(1 / (n : ℝ)) * (∑ k, b (x i) (x j) (x k)) - ∫ t, b (x i) (x j) t ∂μ|} =
      ⋃ i, ⋃ j, bad b ε i j by ext; simp [bad]]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => (measure_iUnion_fintype_le _ _).trans
    (Finset.sum_le_sum fun j _ => pair_tail b hb h hD he hn hd' i j)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_nsmul]
  simp only [nsmul_eq_mul, a]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

end SC.Sampling
