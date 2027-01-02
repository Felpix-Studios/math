import SphericalCodes.Sampling.Calculus.Eigenvectors
import SphericalCodes.Sampling.Functional.Finite
import SphericalCodes.Sampling.Functional.Rows

/-! # Uniform sampling for continuous functions of a symmetric kernel -/

noncomputable section
namespace SC.Sampling
open Kernel MeasureTheory Filter
open scoped RealInnerProductSpace Topology Matrix

variable {a d : ℝ → ℝ → ℝ} {A M : ℝ}

private lemma row_error (ha : Measurable (Function.uncurry a)) (hA : ∀ u v, |a u v| ≤ A)
    (u v : ℝ) (T S : Op) :
    |⟪row a u,T (row a v)⟫ - ⟪row a u,S (row a v)⟫| ≤ A^2 * ‖T-S‖ := by
  rw [← inner_sub_right,← sub_apply]
  have hp := (abs_nonneg _).trans (hA u v)
  refine (abs_real_inner_le_norm _ _).trans ?_
  calc
    _ ≤ A * (‖T-S‖ * A) := mul_le_mul (row_norm ha hA u)
      (((T-S).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (row_norm ha hA v) (norm_nonneg _))) (norm_nonneg _) hp
    _ = _ := by ring

/-- Lemma 6.5. The outer probability covers all entries simultaneously,
including the diagonal. The common interval for functional calculus
contains the spectra by the uniform bound on the kernel. -/
theorem uniform_continuous (ha : Measurable (Function.uncurry a))
    (hd : Measurable (Function.uncurry d)) (hA : ∀ u v, |a u v| ≤ A)
    (hM : ∀ u v, |d u v| ≤ M) (hs : ∀ u v, d u v = d v u)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-M) M)) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => law n {x | ∃ i j : Fin n, ε ≤
      |n * (sample a x * matFun M f (sample d x) * (sample a x)ᵀ) i j -
        ⟪row a (x i),opFun M f (opOf d) (row a (x j))⟫|}) atTop (𝓝 0) := by
  let δ := ε/(4*(A^2+1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hb : A^2 * δ ≤ ε/4 := by
    have h : δ * (4*(A^2+1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [hδ,h]
  obtain ⟨p,hp⟩ := exists_approx_poly hf hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (uniform_polynomial ha hd hA hM p (half_pos he))
    (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun n => measure_mono ?_)
  rintro x ⟨i,j,hij⟩
  have hm := matFun_bound hf (sample_symm hs x) (sample_norm hM x) hp
  have ho := opFun_bound hf (opOf_star hd hM hs) (opOf_norm hd hM) hp
  have h₁ := (sandwich_le hA x _ i j).trans
    ((mul_le_mul_of_nonneg_left hm (sq_nonneg A)).trans hb)
  have h₂ := (row_error ha hA (x i) (x j) _ _).trans
    ((mul_le_mul_of_nonneg_left ho (sq_nonneg A)).trans hb)
  rw [mul_sub,sub_mul,Matrix.sub_apply,mul_sub] at h₁
  refine ⟨i,j,?_⟩
  rw [polynomial_inner ha hd hA hM hs]
  have aux : ∀ a b c d : ℝ, ε ≤ |a-b| → |a-c| ≤ ε/4 → |b-d| ≤ ε/4 → ε/2 ≤ |c-d| :=
    fun a b c d hab hac hbd => by
      rw [abs_sub_comm b] at hbd
      linarith only [hab,hac,hbd,abs_sub_le a c b,abs_sub_le c d b]
  exact aux _ _ _ _ hij h₁ h₂

end SC.Sampling
