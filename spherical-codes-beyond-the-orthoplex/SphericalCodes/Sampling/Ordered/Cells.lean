import SphericalCodes.Sampling.Ordered.Quantiles
import SphericalCodes.Kernel.Representation

/-!
# Sampling continuous kernels on a common grid

On the event that the sorted points track their intervals, the full
sample matrix including its diagonal gives a uniform approximation to
a continuous kernel on the square.
-/

noncomputable section
namespace SC.Sampling.Ordered
open Kernel MeasureTheory Filter Set
open scoped RealInnerProductSpace

variable {n : ℕ}

def squares (M : Mat n) : Square := ∑ i, ∑ j, M i j • tensor (e n i) (e n j)

private lemma on_cell (n : ℕ) :
    ∀ᵐ u ∂μ, ∀ i : Fin n, u ∈ cell i → ∀ k : Fin n,
      e n k u = if k = i then Real.sqrt n else 0 := by
  have h (k : Fin n) : ∀ᵐ u ∂μ, e n k u =
      Real.sqrt n * (cell k).indicator (fun _ => (1:ℝ)) u := by
    unfold e
    filter_upwards [Lp.coeFn_smul (Real.sqrt n)
      (ind ((k:ℝ)/n) (((k:ℝ)+1)/n)),indicatorConstLp_coeFn (p := 2)
      (hs := measurableSet_Ioc) (hμs := measure_ne_top μ (cell k)) (c := (1:ℝ))] with u hs hi
    rw [hs,Pi.smul_apply]
    change _ * ind _ _ u = _
    rw [show ind ((k:ℝ)/n) (((k:ℝ)+1)/n) u = _ from hi]
    rfl
  filter_upwards [ae_all_iff.mpr h] with u hu
  intro i hi k
  rw [hu k]
  split
  · subst k
    simp [hi]
  · rw [indicator_of_notMem (fun hk => ‹k ≠ i› (cell_unique hk hi)),mul_zero]

lemma squares_values (M : Mat n) :
    ∀ᵐ z ∂μ.prod μ, ∀ i j, z.1 ∈ cell i → z.2 ∈ cell j → squares M z = M i j * n := by
  let T := fun i j : Fin n => M i j • tensor (e n i) (e n j)
  have hval (i j : Fin n) :
      ∀ᵐ z ∂μ.prod μ, T i j z = M i j * (e n i z.1 * e n j z.2) := by
    filter_upwards [Lp.coeFn_smul (M i j) (tensor (e n i) (e n j)),tensor_ae (e n i) (e n j)]
      with z hs ht
    unfold T
    rw [hs,Pi.smul_apply,ht,smul_eq_mul]
  have hrow (i : Fin n) :
      ∀ᵐ z ∂μ.prod μ, (∑ j, T i j : Square) z = ∑ j, M i j * (e n i z.1 * e n j z.2) := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (T i),ae_all_iff.mpr (hval i)]
      with z hs ht
    rw [hs]
    exact Finset.sum_congr rfl fun j _ => ht j
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => ∑ j, T i j),ae_all_iff.mpr hrow,
    Measure.quasiMeasurePreserving_fst.ae (on_cell n),
    Measure.quasiMeasurePreserving_snd.ae (on_cell n)] with z hs ht h₁ h₂
  intro i j hi hj
  change (∑ i, ∑ j, T i j : Square) z = _
  rw [hs]
  simp only [ht,h₁ i hi,h₂ j hj]
  simp [mul_ite,ite_mul,Real.mul_self_sqrt]

abbrev ContinuousKernel := BoundedContinuousFunction (ℝ × ℝ) ℝ

def full (f : ContinuousKernel) (x : Fin n → ℝ) : Mat n :=
  Matrix.of fun i j => f (x i,x j) / n

def kernel (f : ContinuousKernel) : Square := BoundedContinuousFunction.toLp 2 (μ.prod μ) ℝ f

lemma continuous_grid (f : ContinuousKernel) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ}, 0 < n → ∀ x : Fin n → ℝ, Tracks x δ →
      ‖squares (full f (sorted x)) - kernel f‖ ≤ ε := by
  let I := Icc (0:ℝ) 1
  obtain ⟨δ, hd, h⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (s := I ×ˢ I) f.continuous.continuousOn) ε hε
  refine ⟨δ,hd,?_⟩
  intro n hn x hx
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hi : ∀ᵐ u ∂μ, u ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  let M := full f (sorted x)
  have hb : ∀ᵐ z ∂μ.prod μ, ‖(squares M - kernel f : Square) z‖ ≤ ε := by
    filter_upwards [Lp.coeFn_sub (squares M) (kernel f),squares_values M,
      BoundedContinuousFunction.coeFn_toLp 2 (μ.prod μ) ℝ f,
      Measure.quasiMeasurePreserving_fst.ae hi,Measure.quasiMeasurePreserving_snd.ae hi]
      with z hs ht hf hu hv
    obtain ⟨i,hui⟩ := cell_exists hn hu
    obtain ⟨j,hvj⟩ := cell_exists hn hv
    have hxy : (sorted x i,sorted x j) ∈ I ×ˢ I :=
      ⟨Ioc_subset_Icc_self (hx i).1,Ioc_subset_Icc_self (hx j).1⟩
    have hz : z ∈ I ×ˢ I := ⟨Ioc_subset_Icc_self hu,Ioc_subset_Icc_self hv⟩
    rw [hs,Pi.sub_apply,ht i j hui hvj,show kernel f z = f z from hf]
    change ‖f (sorted x i,sorted x j) / n * n - f z‖ ≤ ε
    rw [div_mul_cancel₀ _ hp.ne',← dist_eq_norm,dist_comm]
    apply (h z hz _ hxy _).le
    rw [Prod.dist_eq]
    exact max_lt ((hx i).2 _ hui) ((hx j).2 _ hvj)
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound hε.le hb

end SC.Sampling.Ordered
