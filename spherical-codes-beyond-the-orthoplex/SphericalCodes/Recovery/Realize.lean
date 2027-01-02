import Mathlib

/-!
# Realizing projected forms

The difference and residual forms can be semidefinite on infinite
Hilbert spaces. Only their ranges on the selected vectors need to be
finite dimensional. This avoids choosing square roots or bases in the
ambient Hilbert spaces.
-/

noncomputable section
open scoped RealInnerProductSpace Classical
open Module Matrix
namespace SC.Recovery

structure Realization {I : Type} [Fintype I] (G : Matrix I I ℝ) where
  V : Type
  [ng : NormedAddCommGroup V]
  [ip : InnerProductSpace ℝ V]
  [fd : FiniteDimensional ℝ V]
  x : I → V
  gram : ∀ i j, ⟪x i, x j⟫ = G i j
  dim : finrank ℝ V ≤ G.rank

attribute [instance] Realization.ng Realization.ip Realization.fd

variable {I : Type} [Fintype I]

lemma realize {G : Matrix I I ℝ} (hg : G.PosSemidef) : Nonempty (Realization G) := by
  obtain ⟨n, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hg
  let M : Matrix (Fin n) I ℝ := Matrix.of v
  have hM : G = Mᵀ * M := by
    ext i j
    simp [hv, Matrix.sum_apply, M, mul_apply, vecMulVec_apply]
  let U := (Submodule.span ℝ (Set.range M.col)).map
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap
  let x (i : I) : U := ⟨WithLp.toLp 2 (M.col i), M.col i,
    Submodule.subset_span (Set.mem_range_self i), rfl⟩
  refine ⟨⟨U,x,?_,?_⟩⟩
  · intro i j
    rw [Submodule.coe_inner, hM]
    change ⟪WithLp.toLp 2 (M.col i), WithLp.toLp 2 (M.col j)⟫ = _
    simp [EuclideanSpace.inner_toLp_toLp, dotProduct, mul_apply, mul_comm]
  · rw [hM, rank_transpose_mul_self, rank_eq_finrank_span_cols]
    exact Submodule.finrank_map_le _ _

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The matrix of a positive form on a finite list. -/
def form (T : E →L[ℝ] E) (x : I → E) : Matrix I I ℝ :=
  Matrix.of fun i j => ⟪x i, T (x j)⟫

omit [Fintype I] in
@[simp] lemma form_apply (T : E →L[ℝ] E) (x : I → E) (i j : I) :
    form T x i j = ⟪x i, T (x j)⟫ := rfl

lemma form_pos {T : E →L[ℝ] E} (hT : T.IsPositive) (x : I → E) :
    (form T x).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.isHermitian_iff_isSymm.mpr
    ext i j
    rw [transpose_apply, form_apply, form_apply, ← hT.isSymmetric.apply_clm, real_inner_comm]
  · intro v
    have h := hT.inner_nonneg_right (∑ i, v i • x i)
    rw [sum_inner] at h
    simp only [real_inner_smul_left, map_sum, map_smul, inner_sum, real_inner_smul_right] at h
    simpa [dotProduct, mulVec, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using h

lemma form_rank {T : E →L[ℝ] E} {x : I → E} (S : Submodule ℝ E)
    [FiniteDimensional ℝ S] (hx : ∀ i, T (x i) ∈ S) :
    (form T x).rank ≤ finrank ℝ S := by
  let L : S →ₗ[ℝ] (I → ℝ) := LinearMap.pi fun i => (innerₗ E (x i)).comp S.subtype
  rw [rank_eq_finrank_span_cols]
  refine (Submodule.finrank_mono ?_).trans (LinearMap.finrank_range_le L)
  rw [Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨T (x i),hx i⟩,rfl⟩

end SC.Recovery
