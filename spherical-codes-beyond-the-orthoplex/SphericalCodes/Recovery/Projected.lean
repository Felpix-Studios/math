import Mathlib

/-!
# Removing directions outside the selected cells

Write T = 1 - D and let S be a finite-dimensional subspace.
If D is small on the orthogonal complement, every x admits a
correction y orthogonal to S such that T(x-y) lies in S. The corrected
directions use at most dim S minus the nullity of T dimensions.
-/

noncomputable section
open scoped RealInnerProductSpace Classical
open Module ContinuousLinearMap
namespace SC.Recovery

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {S : Submodule ℝ E} [FiniteDimensional ℝ S] {D : E →L[ℝ] E}

def Small (D : E →L[ℝ] E) (S : Submodule ℝ E) : Prop :=
  ∀ y ∈ Sᗮ, ‖D y‖ ≤ ‖y‖ / 2

lemma Small.correct (h : Small D S) (x : E) :
    ∃ y ∈ Sᗮ, (1-D) (x-y) ∈ S := by
  let B := D * Sᗮ.starProjection
  have hb : ‖B‖ < 1 := by
    refine lt_of_le_of_lt (B.opNorm_le_bound (M := 1/2) (by norm_num) ?_) (by norm_num)
    intro z
    have him : Sᗮ.starProjection z ∈ Sᗮ := (Sᗮ.orthogonalProjectionOnto z).property
    exact (h _ him).trans (by linarith [Sᗮ.norm_starProjection_apply_le z])
  let U := Units.oneSub B hb
  let z := (↑U⁻¹ : E →L[ℝ] E) ((1-D) x)
  have he : z - D (Sᗮ.starProjection z) = (1-D) x := by
    change (↑U * ↑U⁻¹ : E →L[ℝ] E) ((1-D) x) = _
    rw [Units.mul_inv]
    rfl
  refine ⟨Sᗮ.starProjection z, (Sᗮ.orthogonalProjectionOnto z).property,?_⟩
  rw [map_sub, ← he, sub_apply, one_apply_eq_self, sub_sub_sub_cancel_right]
  simpa only [S.orthogonal_orthogonal] using
    (Submodule.sub_starProjection_mem_orthogonal (K := Sᗮ) z)

omit [CompleteSpace E] [FiniteDimensional ℝ S] in
lemma Small.coercive (h : Small D S) (y : E) (hy : y ∈ Sᗮ) :
    ‖y‖^2 / 2 ≤ ⟪y,(1-D) y⟫ := by
  rw [sub_apply, one_apply_eq_self, inner_sub_right, real_inner_self_eq_norm_sq]
  nlinarith [real_inner_le_norm y (D y), mul_le_mul_of_nonneg_left (h _ hy) (norm_nonneg y)]

omit [CompleteSpace E] [FiniteDimensional ℝ S] in
lemma Small.norm_bound (h : Small D S) {x y : E} {δ : ℝ} (hδ : 0 ≤ δ)
    (hy : y ∈ Sᗮ) (hp : (1-D) (x-y) ∈ S)
    (ht : ∀ z ∈ Sᗮ, |⟪z,(1-D) x⟫| ≤ ‖z‖ * δ) :
    ‖y‖ ≤ 2 * δ := by
  have he := (S.mem_orthogonal' _).mp hy _ hp
  rw [map_sub, inner_sub_right] at he
  nlinarith [h.coercive _ hy, (abs_le.mp (ht _ hy)).2, norm_nonneg y]

omit [CompleteSpace E] in
lemma Small.dimension (h : Small D S) (N : Submodule ℝ E) [FiniteDimensional ℝ N]
    (hn : ∀ x ∈ N, (1-D) x = 0) :
    finrank ℝ (S ⊓ Nᗮ : Submodule ℝ E) + finrank ℝ N ≤ finrank ℝ S := by
  let Y := S ⊓ Nᗮ
  let L : Y × N →ₗ[ℝ] S :=
    S.orthogonalProjectionOnto.toLinearMap.comp (Y.subtype.coprod N.subtype)
  have hi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨y,n⟩ hz
    have hz' : S.starProjection ((y:E) + (n:E)) = 0 :=
      congrArg Subtype.val hz
    have ho : (y:E) + (n:E) ∈ Sᗮ := by
      simpa only [hz', sub_zero] using (Submodule.sub_starProjection_mem_orthogonal
        (K := S) ((y:E) + (n:E)))
    have hy := (S.mem_orthogonal _).mp ho _ y.property.1
    rw [inner_add_right, (N.mem_orthogonal' _).mp y.property.2 _ n.property, add_zero] at hy
    have hye : (y:E) = 0 := inner_self_eq_zero.mp hy
    rw [hye,zero_add] at ho
    have hn' := h.coercive _ ho
    rw [hn _ n.property,inner_zero_right] at hn'
    have hne : (n:E) = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (n:E)])
    exact Prod.ext (Subtype.ext hye) (Subtype.ext hne)
  have hu := LinearMap.finrank_le_finrank_of_injective hi
  rwa [Module.finrank_prod] at hu

end SC.Recovery
