import SphericalCodes.Sampling.Ordered.Cells
import SphericalCodes.Sampling.Ordered.Moment

/-!
# Lemma 6.4. Sampling in order

The same random ordering works for every member of a fixed finite family.
We allow arbitrary square-integrable kernels and representatives agreeing
almost everywhere. Continuous approximation on the square replaces step
approximation. Quantile control handles the continuous part and the exact
second moment controls the remainder.
-/

noncomputable section
namespace SC.Sampling
open Kernel MeasureTheory Filter
open scoped Topology

namespace Ordered
variable {n : ℕ}

private lemma distance (M N : Mat n) :
    ‖squares M - squares N‖ = hs (lift (M - N)) := by
  rw [lift_sub]
  exact ((represents_lift M).sub (represents_lift N)).norm.symm

private def evaluate (f : ContinuousKernel) (u v : ℝ) := f (u,v)

private lemma diagonal (f : ContinuousKernel) (x : Fin n → ℝ) (hn : 0 < n) :
    ‖squares (sample (evaluate f) x) - squares (full f x)‖ ^ 2 ≤ ‖f‖^2 * (1/(n:ℝ)) := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [distance,hs_sq (lift_fin _).hs,hsSq_lift]
  have row (i : Fin n) :
      ∑ j, ((sample (evaluate f) x - full f x) i j)^2 ≤ ‖f‖^2 / (n:ℝ)^2 := by
    rw [Finset.sum_eq_single i]
    · simp [sample,full,div_pow]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      simpa only [Real.norm_eq_abs,sq_abs] using
        pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm (x i,x i)) 2
    · intro j _ hj
      rw [Matrix.sub_apply,sample,Matrix.of_apply,if_neg hj.symm]
      simp [full,evaluate]
    · simp
  refine (Finset.sum_le_sum fun i _ => row i).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by field_simp)

private lemma difference (v : ℝ → ℝ → ℝ) (f : ContinuousKernel) (x : Fin n → ℝ) :
    ‖squares (sample v x) - squares (sample (evaluate f) x)‖ =
      hs (lift (sample (fun u w => v u w - f (u,w)) x)) := by
  have he : sample v x - sample (evaluate f) x =
      sample (fun u w => v u w - f (u,w)) x := by
    ext i j
    by_cases h : i = j <;> simp [sample,evaluate,h,sub_div]
  rw [distance,he]

private lemma transfer {B : Op} {b : Square} (hB : Represents B b)
    {v : ℝ → ℝ → ℝ} (hv : ∀ᵐ z ∂μ.prod μ, v z.1 z.2 = b z)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (law n).real {x | ε ≤ hs (lift (sample v (sorted x)) - B)} < η := by
  let r := ε/4
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨f,hf⟩ := (BoundedContinuousFunction.toLp_denseRange ℝ (μ.prod μ) (p := 2) ℝ
    (by norm_num)).exists_dist_lt b
      (show 0 < min r (Real.sqrt (η/2) * r) by positivity)
  change dist b (kernel f) < _ at hf
  rw [dist_eq_norm,lt_min_iff] at hf
  obtain ⟨δ,hd,hgrid⟩ := continuous_grid f hr
  have hlim : Tendsto (fun m : ℕ => ‖f‖^2 * (1/(m:ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.const_mul (‖f‖^2)
  let w := fun u t => v u t - f (u,t)
  have hw : ∀ᵐ z ∂μ.prod μ, w z.1 z.2 = (b - kernel f : Square) z := by
    filter_upwards [hv,Lp.coeFn_sub b (kernel f),
      BoundedContinuousFunction.coeFn_toLp 2 (μ.prod μ) ℝ f] with z hz hs he
    unfold w
    rw [hs,Pi.sub_apply,hz,show kernel f z = f z from he]
  filter_upwards [eventually_gt_atTop 0,hlim.eventually (gt_mem_nhds (sq_pos_of_pos hr)),
    (quantiles hd).eventually (gt_mem_nhds (half_pos hη))] with n hn hdiag hq
  let s : Set (Fin n → ℝ) := {x | r ≤ hs (lift (sample w (sorted x)))}
  let t : Set (Fin n → ℝ) := {x | ¬ Tracks x δ}
  have hsub : {x | ε ≤ hs (lift (sample v (sorted x)) - B)} ⊆ s ∪ t := by
    intro x hx
    by_contra! h
    have h₁ : hs (lift (sample w (sorted x))) < r := lt_of_not_ge (fun a => h (.inl a))
    have h₂ : Tracks x δ := by_contra fun a => h (.inr a)
    let y := sorted x
    let A := squares (sample v y)
    let C := squares (sample (evaluate f) y)
    let D := squares (full f y)
    have hac : ‖A-C‖ < r := (difference v f y).trans_lt h₁
    have hcd : ‖C-D‖ ≤ r := le_of_sq_le_sq ((diagonal f y hn).trans hdiag.le) hr.le
    have hde : ‖D-kernel f‖ ≤ r := hgrid hn x h₂
    have heb : ‖kernel f - b‖ < r := by rw [norm_sub_rev]; exact hf.1
    have hba : ε ≤ ‖A-b‖ := hx.trans_eq ((represents_lift _).sub hB).norm
    have hle : ‖A-b‖ ≤ ‖A-C‖ + ‖C-D‖ + ‖D-kernel f‖ + ‖kernel f - b‖ := by
      refine (norm_sub_le_norm_sub_add_norm_sub A (kernel f) b).trans ?_
      refine add_le_add_left ((norm_sub_le_norm_sub_add_norm_sub A D (kernel f)).trans ?_) _
      exact add_le_add_left (norm_sub_le_norm_sub_add_norm_sub A C D) _
    linarith only [hba,hle,hac,hcd,hde,heb,show 4*r = ε by unfold r; ring]
  have hs : (law n).real s ≤ η/2 := by
    refine (tail hw hn hr).trans ((div_le_iff₀ (sq_pos_of_pos hr)).mpr ?_)
    have hp := pow_le_pow_left₀ (norm_nonneg _) hf.2.le 2
    rwa [mul_pow,Real.sq_sqrt (half_pos hη).le] at hp
  exact ((measureReal_mono hsub).trans (measureReal_union_le s t)).trans_lt
    ((add_lt_add_of_le_of_lt hs hq).trans_eq (add_halves η))

end Ordered
open Ordered

/-- An ordered iid sample converges to its kernel in Hilbert–Schmidt norm
in probability. The representative need only agree almost everywhere. -/
theorem ordered_single {B : Op} {b : Square} (hB : Represents B b)
    {v : ℝ → ℝ → ℝ} (hv : ∀ᵐ z ∂μ.prod μ, v z.1 z.2 = b z)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (law n).real
      {x | ε ≤ hs (lift (sample v (x ∘ Tuple.sort x)) - B)}) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  filter_upwards [transfer hB hv hε hη] with n hn
  rwa [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]

/-- Lemma 6.4 for a finite family, with the same permutation for every kernel. -/
theorem ordered {ι : Type*} [Finite ι] {B : ι → Op} {b : ι → Square}
    (hB : ∀ i, Represents (B i) (b i)) {v : ι → ℝ → ℝ → ℝ}
    (hv : ∀ i, ∀ᵐ z ∂μ.prod μ, v i z.1 z.2 = b i z) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (law n).real
      {x | ∃ i, ε ≤ hs (lift (sample (v i) (x ∘ Tuple.sort x)) - B i)}) atTop (𝓝 0) := by
  let _ := Fintype.ofFinite ι
  let s := fun (i : ι) (n : ℕ) =>
    {x : Fin n → ℝ | ε ≤ hs (lift (sample (v i) (x ∘ Tuple.sort x)) - B i)}
  refine (union_limit s (fun i => ordered_single (hB i) (hv i) hε)).congr' ?_
  apply Eventually.of_forall
  intro n
  apply congrArg (law n).real
  ext x
  simp [s]

end SC.Sampling
