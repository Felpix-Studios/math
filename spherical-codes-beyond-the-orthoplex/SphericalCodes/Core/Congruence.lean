import SphericalCodes.Core.Minimum

/-!
# From Gram matrices to isometries

Extend an alignment one label at a time. At each step the normal of
the reflecting hyperplane is perpendicular to every previous image.
This works for repeated points and for codes that do not span.
-/

noncomputable section
namespace SC
open EndStatement Submodule
open scoped RealInnerProductSpace

variable {d n : ℕ} {x y : Fin n → Space d}

private lemma align (h : ∀ i j, ⟪x i,x j⟫ = ⟪y i,y j⟫) (s : Finset (Fin n)) :
    ∃ U : Space d ≃ₗᵢ[ℝ] Space d, ∀ i ∈ s, U (x i) = y i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨LinearIsometryEquiv.refl ℝ _, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨U,hU⟩ := ih
    have hn : ‖U (x i)‖ = ‖y i‖ := by
      rw [U.norm_map]
      have hi := h i i
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hi
      nlinarith [norm_nonneg (x i), norm_nonneg (y i)]
    refine ⟨U.trans (ℝ ∙ (U (x i) - y i))ᗮ.reflection, ?_⟩
    intro j hj
    rw [LinearIsometryEquiv.trans_apply]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact reflection_sub hn
    · rw [← hU j hj]
      apply reflection_mem_subspace_eq_self
      rw [mem_orthogonal_singleton_iff_inner_left, inner_sub_right,
        LinearIsometryEquiv.inner_map_map, h j i, hU j hj, sub_self]

/-- Gram congruence is equivalent to a single orthogonal change of coordinates
and a permutation of the labels. -/
theorem congruent_iff_orthogonal :
    EndStatement.Congruent x y ↔ ∃ (e : Equiv.Perm (Fin n)) (U : Space d ≃ₗᵢ[ℝ] Space d),
      ∀ i, U (x i) = y (e i) := by
  constructor
  · rintro ⟨e,h⟩
    obtain ⟨U,hU⟩ := align (x := x) (y := y ∘ e) h Finset.univ
    exact ⟨e,U,fun i => hU i (Finset.mem_univ i)⟩
  · rintro ⟨e,U,h⟩
    exact ⟨e,fun i j => by rw [← h i, ← h j, LinearIsometryEquiv.inner_map_map]⟩

/-- On the unit sphere, the same criterion is equality of the distance matrices. -/
theorem congruent_iff_dist {s t : ℝ} (hx : Code x s) (hy : Code y t) :
    EndStatement.Congruent x y ↔ ∃ e : Equiv.Perm (Fin n),
      ∀ i j, dist (x i) (x j) = dist (y (e i)) (y (e j)) := by
  rw [congruent_iff_orthogonal]
  constructor
  · rintro ⟨e,U,h⟩
    exact ⟨e,fun i j => by rw [← h i, ← h j, U.isometry.dist_eq]⟩
  · rintro ⟨e,h⟩
    apply congruent_iff_orthogonal.mp
    refine ⟨e,fun i j => ?_⟩
    have he := congrArg (fun a : ℝ => a^2) (h i j)
    simp only [dist_eq_norm, norm_sub_sq_real, code_norm hx, code_norm hy] at he
    linarith

end SC
