import SphericalCodes.Kernel.Integral
import SphericalCodes.Sampling.Functional.Polynomial

/-! # From iterated integrals to functions of the integral operator -/

noncomputable section
namespace SC.Sampling
open Kernel MeasureTheory Filter ContinuousLinearMap
open scoped RealInnerProductSpace

variable {a d : ℝ → ℝ → ℝ} {A M : ℝ}

private def asL2 {α : Type*} [MeasurableSpace α] (ν : Measure α) (f : α → ℝ) : Lp ℝ 2 ν := by
  classical
  exact if h : MemLp f 2 ν then h.toLp f else 0

private lemma asL2_ae {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {f : α → ℝ} (hf : Measurable f) (hM : ∀ x, |f x| ≤ M) :
    ∀ᵐ x ∂ν, asL2 ν f x = f x := by
  have h : MemLp f 2 ν := MemLp.of_bound hf.aestronglyMeasurable M
    (.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM x)
  rw [asL2,dif_pos h]
  exact h.coeFn_toLp

/-- A row of the chosen bounded measurable representative. -/
def row (a : ℝ → ℝ → ℝ) (x : ℝ) : H := asL2 μ (a x)

/-- The integral operator on L² of the unit interval. -/
def opOf (d : ℝ → ℝ → ℝ) : Op := integralOp (asL2 (μ.prod μ) (Function.uncurry d))

lemma row_ae (ha : Measurable (Function.uncurry a)) (hA : ∀ u v, |a u v| ≤ A) (u : ℝ) :
    ∀ᵐ v ∂μ, row a u v = a u v :=
  asL2_ae (ha.comp (measurable_const.prodMk measurable_id)) (hA u)

lemma row_norm (ha : Measurable (Function.uncurry a)) (hA : ∀ u v, |a u v| ≤ A) (u : ℝ) :
    ‖row a u‖ ≤ A := by
  have he := (abs_nonneg _).trans (hA u 0)
  have hb : ∀ᵐ v ∂μ, ‖row a u v‖ ≤ A := by
    filter_upwards [row_ae ha hA u] with v hv
    rw [hv,Real.norm_eq_abs]
    exact hA _ _
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound he hb

lemma opOf_rep (hd : Measurable (Function.uncurry d)) (hM : ∀ u v, |d u v| ≤ M) :
    ∃ w : Square, Represents (opOf d) w ∧ ∀ᵐ z ∂μ.prod μ, w z = d z.1 z.2 :=
  ⟨_,represents_op _,asL2_ae hd (fun z => hM z.1 z.2)⟩

lemma opOf_star (hd : Measurable (Function.uncurry d)) (hM : ∀ u v, |d u v| ≤ M)
    (hs : ∀ u v, d u v = d v u) : star (opOf d) = opOf d := by
  obtain ⟨w,hw,he⟩ := opOf_rep hd hM
  apply Represents.unique_op _ hw
  apply hw.adjoint
  filter_upwards [he,Measure.measurePreserving_swap.quasiMeasurePreserving.ae he] with z hz hz'
  rw [hz,hz']
  exact hs _ _

lemma opOf_norm (hd : Measurable (Function.uncurry d)) (hM : ∀ u v, |d u v| ≤ M) :
    ‖opOf d‖ ≤ M := by
  obtain ⟨w,hw,he⟩ := opOf_rep hd hM
  have hb : ∀ᵐ z ∂μ.prod μ, ‖w z‖ ≤ M := by
    filter_upwards [he] with z hz
    rw [hz,Real.norm_eq_abs]
    exact hM _ _
  refine (norm_le_hs hw.hs).trans ?_
  rw [hw.norm]
  simpa [measureUnivNNReal] using
    Lp.norm_le_of_ae_bound ((abs_nonneg _).trans (hM 0 0)) hb

theorem row_power (ha : Measurable (Function.uncurry a)) (hd : Measurable (Function.uncurry d))
    (hA : ∀ u v, |a u v| ≤ A) (hM : ∀ u v, |d u v| ≤ M) (hs : ∀ u v, d u v = d v u)
    (k : ℕ) (u : ℝ) : row (powKer a d k) u = (opOf d ^ k) (row a u) := by
  induction k with
  | zero => simp [powKer]
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,← ih]
    obtain ⟨w,hw,he⟩ := opOf_rep hd hM
    apply Lp.ext
    filter_upwards [row_ae (powKer_measurable ha hd (k+1)) (powKer_bound hA hM (k+1)) u,
      hw.apply_ae (row (powKer a d k) u),Measure.ae_ae_of_ae_prod he] with v hv h hw'
    rw [hv,h,powKer,compose]
    apply integral_congr_ae
    filter_upwards [row_ae (powKer_measurable ha hd k) (powKer_bound hA hM k) u,hw']
      with t ht ht'
    rw [ht,ht']
    exact congrArg _ (hs t v)

theorem polynomial_inner (ha : Measurable (Function.uncurry a))
    (hd : Measurable (Function.uncurry d)) (hA : ∀ u v, |a u v| ≤ A)
    (hM : ∀ u v, |d u v| ≤ M) (hs : ∀ u v, d u v = d v u)
    (p : Polynomial ℝ) (u v : ℝ) :
    ∑ k ∈ p.support, p.coeff k * innerKer a d k u v =
      ⟪row a u,(Polynomial.aeval (opOf d) p) (row a v)⟫ := by
  rw [polynomial_sum,sum_apply,inner_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_apply,real_inner_smul_right]
  have hs' : star (opOf d ^ k) = opOf d ^ k := by rw [star_pow,opOf_star hd hM hs]
  rw [← hs',star_eq_adjoint,adjoint_inner_right,← row_power ha hd hA hM hs]
  congr 1
  simp only [innerKer,L2.inner_def,Real.inner_apply]
  apply integral_congr_ae
  filter_upwards [row_ae (powKer_measurable ha hd k) (powKer_bound hA hM k) u,
    row_ae ha hA v] with w hw hw'
  rw [hw,hw']

end SC.Sampling
