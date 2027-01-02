import SphericalCodes.Sampling.Calculus.Polynomial
import SphericalCodes.Kernel.Defs

/-!
# Continuous functions of real self-adjoint operators

Use the norm limit of one sequence of uniformly approximating polynomials.
The norm estimate for differences of polynomials gives convergence and
bounds the error for any other polynomial. The matrix realization uses
the same sequence under the Euclidean operator equivalence.
-/

noncomputable section
namespace SC.Sampling
open Kernel Filter Polynomial
open scoped Topology

variable {M δ : ℝ} {f : ℝ → ℝ} {p : Polynomial ℝ}

theorem exists_approx_poly (hf : ContinuousOn f (Set.Icc (-M) M)) (hδ : 0 < δ) :
    ∃ p : Polynomial ℝ, ∀ x ∈ Set.Icc (-M) M, |f x - p.eval x| ≤ δ := by
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn _ _ _ hf _ hδ
  exact ⟨p,fun x hx => by rw [abs_sub_comm]; exact (hp x hx).le⟩

private def approxPoly (M : ℝ) (f : ℝ → ℝ) (n : ℕ) : Polynomial ℝ :=
  Classical.epsilon fun p : Polynomial ℝ =>
    ∀ x ∈ Set.Icc (-M) M, |f x - p.eval x| ≤ 1 / ((n:ℝ) + 1)

private lemma approxPoly_le (hf : ContinuousOn f (Set.Icc (-M) M)) (n : ℕ)
    (x : ℝ) (hx : x ∈ Set.Icc (-M) M) :
    |(approxPoly M f n).eval x - f x| ≤ 1 / ((n:ℝ) + 1) := by
  rw [abs_sub_comm]
  exact Classical.epsilon_spec
    (exists_approx_poly hf (show 0 < 1 / ((n:ℝ) + 1) by positivity)) x hx

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {T : E →L[ℝ] E}

private def calculus (M : ℝ) (f : ℝ → ℝ) (T : E →L[ℝ] E) : E →L[ℝ] E :=
  limUnder atTop fun n => aeval T (approxPoly M f n)

private lemma approx_cauchy (hf : ContinuousOn f (Set.Icc (-M) M)) (hT : star T = T)
    (ht : ‖T‖ ≤ M) : CauchySeq (fun n => aeval T (approxPoly M f n)) := by
  apply cauchySeq_of_le_tendsto_0' (fun n : ℕ => 2 * (1 / ((n:ℝ) + 1)))
  · intro n m hnm
    rw [dist_eq_norm,← aeval_sub]
    apply aeval_bound hT ht
    intro x hx
    rw [eval_sub,two_mul]
    refine (abs_sub_le _ (f x) _).trans (add_le_add (approxPoly_le hf n x hx) ?_)
    rw [abs_sub_comm]
    exact (approxPoly_le hf m x hx).trans
      (one_div_le_one_div_of_le (by positivity) (by gcongr))
  · simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2

private lemma calculus_bound (hf : ContinuousOn f (Set.Icc (-M) M))
    (hT : star T = T) (ht : ‖T‖ ≤ M)
    (hp : ∀ x ∈ Set.Icc (-M) M, |f x - p.eval x| ≤ δ) :
    ‖calculus M f T - aeval T p‖ ≤ δ := by
  obtain ⟨B,hB⟩ := cauchySeq_tendsto_of_complete (approx_cauchy hf hT ht)
  rw [calculus,hB.limUnder_eq]
  have he := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add_const δ
  rw [zero_add] at he
  refine le_of_tendsto_of_tendsto (hB.sub_const _).norm he (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [← aeval_sub]
  apply aeval_bound hT ht
  intro x hx
  rw [eval_sub]
  exact (abs_sub_le _ (f x) _).trans (add_le_add (approxPoly_le hf n x hx) (hp x hx))

end

def opFun (M : ℝ) (f : ℝ → ℝ) (T : Op) : Op := calculus M f T

theorem opFun_bound {T : Op} (hf : ContinuousOn f (Set.Icc (-M) M))
    (hT : star T = T) (ht : ‖T‖ ≤ M) (hp : ∀ x ∈ Set.Icc (-M) M, |f x - p.eval x| ≤ δ) :
    ‖opFun M f T - aeval T p‖ ≤ δ :=
  calculus_bound hf hT ht hp

variable {n : ℕ}

def matFun (M : ℝ) (f : ℝ → ℝ) (T : Mat n) : Mat n :=
  let e := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)
  e.symm (calculus M f (e T))

theorem matFun_bound {T : Mat n} (hf : ContinuousOn f (Set.Icc (-M) M))
    (hT : T.IsSymm) (ht : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) T‖ ≤ M)
    (hp : ∀ x ∈ Set.Icc (-M) M, |f x - p.eval x| ≤ δ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (matFun M f T - aeval T p)‖ ≤ δ := by
  let e := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)
  have hs : star (e T) = e T := (Matrix.isHermitian_iff_isSymm.mpr hT).isSelfAdjoint.map e
  change ‖e (e.symm (calculus M f (e T)) - aeval T p)‖ ≤ δ
  rw [map_sub,e.apply_symm_apply,← aeval_algHom_apply]
  exact calculus_bound hf hs ht hp

end SC.Sampling
