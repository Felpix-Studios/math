import SphericalCodes.Sampling.Defs

/-!
# Empirical distribution functions

At a fixed cutoff, Chebyshev's inequality for the sum of the coordinate
indicators gives convergence of the empirical proportion. We use the real
value of the outer measure so the bounds apply to arbitrary bad events.
-/

noncomputable section
namespace SC.Sampling.Ordered
open Kernel MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

variable {n : ℕ}

lemma coord (i : Fin n) :
    MeasurePreserving (fun x : Fin n → ℝ => x i) (law n) μ :=
  measurePreserving_eval (fun _ : Fin n => μ) i

lemma pair {i j : Fin n} (h : i ≠ j) :
    MeasurePreserving (fun x : Fin n → ℝ => (x i,x j)) (law n) (μ.prod μ) := by
  have hi : iIndepFun (fun i (x : Fin n → ℝ) => x i) (law n) :=
    iIndepFun_pi (X := fun _ => id) (μ := fun _ : Fin n => μ) (fun _ => aemeasurable_id)
  refine ⟨(coord i).measurable.prodMk (coord j).measurable, ?_⟩
  rw [(hi.indepFun h).map_prod_eq_prod_map_map (coord i).measurable.aemeasurable
    (coord j).measurable.aemeasurable, (coord i).map_eq, (coord j).map_eq]

lemma integral_coord {α : Type} [MeasurableSpace α] {ν : Measure α}
    {p : (Fin n → ℝ) → α} (hp : MeasurePreserving p (law n) ν)
    {g : α → ℝ} (hg : Integrable g ν) :
    (∫ x, g (p x) ∂law n) = ∫ z, g z ∂ν := by
  rw [← integral_map hp.measurable.aemeasurable, hp.map_eq]
  rw [hp.map_eq]
  exact hg.aestronglyMeasurable

lemma union_limit {ι : Type*} [Fintype ι] (s : ι → ∀ m : ℕ, Set (Fin m → ℝ))
    (h : ∀ i, Tendsto (fun m => (law m).real (s i m)) atTop (𝓝 0)) :
    Tendsto (fun m => (law m).real (⋃ i, s i m)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun m => measureReal_iUnion_fintype_le _) ?_
  simpa using tendsto_finsetSum (f := fun i m => (law m).real (s i m))
    (a := fun _ => 0) Finset.univ (fun i _ => h i)

def hits (t : ℝ) (x : Fin n → ℝ) :=
  ∑ i, (Ioc 0 t).indicator (fun _ => (1:ℝ)) (x i)

lemma empirical {t δ : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hd : 0 < δ) :
    Tendsto (fun m : ℕ => (law m).real {x | m * δ ≤ |hits t x - m * t|}) atTop (𝓝 0) := by
  let g := (Ioc 0 t).indicator (fun _ => (1:ℝ))
  have hg : MemLp g 2 μ := (memLp_const 1).indicator measurableSet_Ioc
  have hm : (∫ x, g x ∂μ) = t := by
    unfold g
    rw [integral_indicator_const _ measurableSet_Ioc,
      Measure.real,μ,Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioc le_rfl ht.2), Real.volume_Ioc,
      sub_zero, ENNReal.toReal_ofReal ht.1, smul_eq_mul,mul_one]
  have hv : 0 ≤ variance g μ := variance_nonneg _ _
  have hlim : Tendsto (fun m : ℕ => variance g μ / δ^2 * (1/(m:ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.const_mul (variance g μ / δ^2)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with m hm'
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr hm'
  let f (i : Fin m) (x : Fin m → ℝ) := g (x i)
  have hf (i : Fin m) : MemLp (f i) 2 (law m) := hg.comp_measurePreserving (coord i)
  have hs : MemLp (hits t) 2 (law m) := memLp_finsetSum Finset.univ (f := f) (fun i _ => hf i)
  have he : (∫ x, hits t x ∂law m) = m * t := by
    have hi (i : Fin m) : (∫ x, f i x ∂law m) = t :=
      (integral_coord (coord i) (hg.integrable (by norm_num))).trans hm
    unfold hits
    rw [integral_finsetSum (f := f) _ (fun i _ => (hf i).integrable (by norm_num))]
    simp [hi]
  have he' : variance (hits t) (law m) = m * variance g μ := by
    have hsum : (hits t : (Fin m → ℝ) → ℝ) = ∑ i, f i := by
      funext x
      simp only [Finset.sum_apply]
      rfl
    rw [hsum]
    exact (variance_sum_pi (X := fun _ => g) (μ := fun _ : Fin m => μ)
      (fun _ => hg)).trans (by simp)
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (meas_ge_le_variance_div_sq hs (mul_pos hp hd))
  rw [he,he',ENNReal.toReal_ofReal (by positivity)] at h
  refine h.trans (le_of_eq ?_)
  field_simp

end SC.Sampling.Ordered
