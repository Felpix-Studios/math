import Mathlib

/-!
# A polynomial norm bound for real self-adjoint operators

For a polynomial of degree d and a vector x, the span of x, T x, …, Tᵈ x
contains all powers needed to evaluate the polynomial at x. Orthogonally
compressing T to this span preserves those vectors. This reduces the bound
to the finite-dimensional spectral theorem.
-/

noncomputable section
namespace SC.Sampling
open Polynomial ContinuousLinearMap Module
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T : E →L[ℝ] E} {M δ : ℝ} {p : Polynomial ℝ}

private lemma inner_poly (hs : T.toLinearMap.IsSymmetric)
    {b : E} {d : ℝ} (he : T b = d • b) (x : E) (p : Polynomial ℝ) :
    ⟪b,(aeval T p) x⟫ = p.eval d * ⟪b,x⟫ := by
  have hp (i : ℕ) : ⟪b,(T^i) x⟫ = d^i * ⟪b,x⟫ := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',mul_apply_eq_comp]
      have ht : ⟪b,T ((T^i) x)⟫ = ⟪T b,(T^i) x⟫ := (hs b _).symm
      rw [ht,he,real_inner_smul_left,ih,pow_succ',mul_assoc]
  rw [aeval_eq_sum_range, eval_eq_sum_range, sum_apply, inner_sum, Finset.sum_mul]
  simp only [smul_apply,real_inner_smul_right,hp,mul_assoc]

private lemma finite_bound [FiniteDimensional ℝ E] (hs : T.toLinearMap.IsSymmetric)
    (ht : ‖T‖ ≤ M) (hδ : 0 ≤ δ) (hp : ∀ x ∈ Set.Icc (-M) M, |p.eval x| ≤ δ)
    (x : E) : ‖(aeval T p) x‖ ≤ δ * ‖x‖ := by
  let b := hs.eigenvectorBasis rfl
  let d := hs.eigenvalues rfl
  have he (i) : T (b i) = d i • b i := by
    simpa only [RCLike.ofReal_real_eq_id,id_eq,b,d] using! hs.apply_eigenvectorBasis rfl i
  have hd (i) : d i ∈ Set.Icc (-M) M := by
    refine abs_le.mp (le_trans ?_ ht)
    simpa only [he, norm_smul, Real.norm_eq_abs, b.orthonormal.norm_eq_one,mul_one] using
      T.le_opNorm (b i)
  apply le_of_sq_le_sq _ (by positivity)
  rw [← b.sum_sq_inner_right,mul_pow,← b.sum_sq_inner_right x,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [inner_poly hs (he i),mul_pow,← sq_abs (p.eval (d i))]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hp _ (hd i)) 2)
    (sq_nonneg _)

private lemma compressed_bound (hs : T.toLinearMap.IsSymmetric)
    (ht : ‖T‖ ≤ M) (hδ : 0 ≤ δ) (hp : ∀ x ∈ Set.Icc (-M) M, |p.eval x| ≤ δ)
    (x : E) (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (hv : ∀ i ≤ p.natDegree, (T ^ i) x ∈ V) :
    ‖(aeval T p) x‖ ≤ δ * ‖x‖ := by
  let R := V.orthogonalProjectionOnto ∘L T ∘L V.subtypeL
  let v : V := ⟨x, by simpa using hv 0 (Nat.zero_le _)⟩
  have hr : R.toLinearMap.IsSymmetric := by
    intro y z
    change ⟪V.orthogonalProjectionOnto (T y),z⟫ = ⟪y,V.orthogonalProjectionOnto (T z)⟫
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact hs _ _
  have hn : ‖R‖ ≤ M := by
    refine (R.opNorm_le_bound (norm_nonneg T) fun y => ?_).trans ht
    exact (V.norm_orthogonalProjectionOnto_apply_le (T y)).trans (T.le_opNorm _)
  have he (i : ℕ) (hi : i ≤ p.natDegree) : ((R ^ i) v : E) = (T ^ i) x := by
    induction i with
    | zero => simp [v]
    | succ i ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp]
      change V.starProjection (T ((R^i) v)) = _
      rw [ih (by omega)]
      refine Submodule.starProjection_eq_self_iff.mpr ?_
      simpa only [pow_succ',mul_apply_eq_comp] using hv _ hi
  have ha : ((aeval R p) v : E) = (aeval T p) x := by
    rw [aeval_eq_sum_range,aeval_eq_sum_range,sum_apply,sum_apply,Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [smul_apply,smul_apply,Submodule.coe_smul_of_tower,he i (Nat.le_of_lt_succ
      (Finset.mem_range.mp hi))]
  rw [← ha,Submodule.norm_coe]
  exact finite_bound hr hn hδ hp v

theorem aeval_bound [CompleteSpace E] (hs : star T = T) (ht : ‖T‖ ≤ M)
    (hp : ∀ x ∈ Set.Icc (-M) M, |p.eval x| ≤ δ) : ‖aeval T p‖ ≤ δ := by
  have hm : 0 ≤ M := (norm_nonneg T).trans ht
  have hδ := (abs_nonneg _).trans (hp 0 ⟨neg_nonpos.mpr hm,hm⟩)
  apply ContinuousLinearMap.opNorm_le_bound _ hδ
  intro x
  let V := Submodule.span ℝ (Set.range fun i : Fin (p.natDegree + 1) => (T ^ (i:ℕ)) x)
  let _ : FiniteDimensional ℝ V := Module.Finite.span_of_finite ℝ (Set.finite_range _)
  exact compressed_bound (isSelfAdjoint_iff_isSymmetric.mp hs) ht hδ hp x V fun i hi =>
    Submodule.subset_span ⟨⟨i,Nat.lt_succ_of_le hi⟩,rfl⟩

end SC.Sampling
