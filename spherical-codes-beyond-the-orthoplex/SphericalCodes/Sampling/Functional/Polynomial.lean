import SphericalCodes.Sampling.Functional.Quadrature

/-! # Uniform sampling of polynomial functions of the matrix -/
noncomputable section
namespace SC.Sampling
open Kernel MeasureTheory Filter Finset Matrix
open scoped Topology

variable {a d : ℝ → ℝ → ℝ} {U V : Arrays} {A D : ℝ}

lemma uniform_approx_iff : UniformApprox U a 0 ↔
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => law n {x | ∃ i j : Fin n,
      ε ≤ |n * U n x i j - a (x i) (x j)|}) atTop (𝓝 0) := by
  simp only [UniformApprox,ite_self,add_zero]

lemma UniformApprox.add (hu : UniformApprox U a 0) (hv : UniformApprox V d 0) :
    UniformApprox (fun n x => U n x + V n x) (fun u v => a u v + d u v) 0 := by
  rw [uniform_approx_iff] at *
  intro ε he
  refine negligible_union (hu _ (half_pos he)) (hv _ (half_pos he)) ?_
  refine Eventually.of_forall fun n => ?_
  rintro x ⟨i,j,hij⟩
  by_contra hx
  have h₁ : |n * U n x i j - a (x i) (x j)| < ε/2 :=
    lt_of_not_ge fun h => hx (.inl ⟨i,j,h⟩)
  have h₂ : |n * V n x i j - d (x i) (x j)| < ε/2 :=
    lt_of_not_ge fun h => hx (.inr ⟨i,j,h⟩)
  rw [Matrix.add_apply,mul_add,add_sub_add_comm] at hij
  have h := hij.trans (abs_add_le _ _)
  linarith only [h,h₁,h₂]

lemma UniformApprox.smul (hu : UniformApprox U a 0) (c : ℝ) :
    UniformApprox (fun n x => c • U n x) (fun u v => c * a u v) 0 := by
  rw [uniform_approx_iff] at *
  intro ε he
  have hp : 0 < |c|+1 := by positivity
  let η := ε/(|c|+1)
  have hη : 0 < η := div_pos he hp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hu η hη)
    (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun n => measure_mono ?_)
  rintro x ⟨i,j,hij⟩
  rw [Matrix.smul_apply,smul_eq_mul,mul_left_comm,← mul_sub,abs_mul] at hij
  refine ⟨i,j,(div_le_iff₀ hp).mpr ?_⟩
  linarith only [hij,abs_nonneg (n * U n x i j - a (x i) (x j))]

lemma UniformApprox.sum {ι : Type} (S : Finset ι) (B : ι → Arrays) (b : ι → ℝ → ℝ → ℝ)
    (h : ∀ k, UniformApprox (B k) (b k) 0) :
    UniformApprox (fun n x => ∑ k ∈ S, B k n x) (fun u v => ∑ k ∈ S, b k u v) 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [uniform_approx_iff]
    intro ε he
    simp [he.not_ge]
  | @insert k S hk ih =>
    simp_rw [sum_insert hk]
    exact (h k).add ih

lemma polynomial_sum {R : Type*} [Ring R] [Algebra ℝ R] (B : R) (p : Polynomial ℝ) :
    Polynomial.aeval B p = ∑ k ∈ p.support, p.coeff k • B^k := by
  rw [Polynomial.aeval_def,Polynomial.eval₂_eq_sum,Polynomial.sum_def]
  simp only [Algebra.smul_def]

/-- Lemma 6.5 for polynomials, including the diagonal of the resulting matrix. -/
theorem uniform_polynomial (ha : Measurable (Function.uncurry a))
    (hd : Measurable (Function.uncurry d)) (hA : ∀ u v, |a u v| ≤ A)
    (hD : ∀ u v, |d u v| ≤ D) (p : Polynomial ℝ) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => law n {x | ∃ i j : Fin n, ε ≤
      |n * (sample a x * Polynomial.aeval (sample d x) p * (sample a x)ᵀ) i j -
        ∑ k ∈ p.support, p.coeff k * innerKer a d k (x i) (x j)|}) atTop (𝓝 0) := by
  have h := UniformApprox.sum p.support _ _ fun k =>
    (approx_monomial ha hd hA hD k).smul (p.coeff k)
  simpa only [polynomial_sum,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
    using uniform_approx_iff.mp h ε he

end SC.Sampling
