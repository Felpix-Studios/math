import GraphSphericity.Axes.Signs

/-! # A large independent set in a residue with all triangles negative -/

noncomputable section
namespace GS.Residue
open Axes Finset

variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma diagonal (x : V) : sign G x x = -1 := by simp [sign]

/-- The signs to a single chosen vertex determine the complete bipartition. -/
lemma colors (U : Finset V) (h : U.Nonempty)
    (hr : ¬ ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ triangle G x y z = 1) :
    ∃ c : V → ℝ, (∀ x, c x = 1 ∨ c x = -1) ∧
      ∀ x ∈ U, ∀ y ∈ U, sign G x y = -(c x * c y) := by
  obtain ⟨z,hz⟩ := h
  refine ⟨sign G z,sign_cases G z,fun x hx y hy => ?_⟩
  by_cases hzx : z = x
  · subst x; simp [diagonal]
  by_cases hzy : z = y
  · subst y; rw [diagonal,sign_comm G x z]; ring
  by_cases hxy : x = y
  · subst x; rw [diagonal,← sq,sign_sq]
  have ht : triangle G z x y ≠ 1 :=
    fun he => hr ⟨z,hz,x,hx,y,hy,hzx,hzy,hxy,he⟩
  have hs : triangle G z x y ^ 2 = 1 := by simp [triangle,mul_pow,sign_sq]
  have hn := (sq_eq_one_iff.mp hs).resolve_left ht
  unfold triangle at hn
  linear_combination sign G x y * hn - sign G z x * sign G z y * sign_sq G x y

/-- Choose a larger color class T. Every vertex has constant sign to T,
including vertices of T itself under the diagonal convention. -/
lemma large_class (U : Finset V) (n : ℕ) (hn : 2*(n+1) ≤ U.card)
    (hm : 4*(n+1) ≤ U.card + 5)
    (hr : ¬ ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ triangle G x y z = 1) :
    ∃ (T : Finset V) (η : V → ℝ), T ⊆ U ∧ 2*n ≤ T.card ∧
      (∀ x ∈ T, η x = -1) ∧ ∀ x ∈ U, ∀ y ∈ T, sign G x y = η x := by
  obtain ⟨c,hc,hs⟩ := colors G U (card_pos.mp (by omega)) hr
  have ht : ∃ t : ℝ, t^2 = 1 ∧ 2*n ≤ (U.filter fun x => c x = t).card := by
    have he := card_filter_add_card_filter_not (s := U) (fun x => c x = 1)
    by_cases h : 2*n ≤ (U.filter fun x => c x = 1).card
    · exact ⟨1,by norm_num,h⟩
    refine ⟨-1,by norm_num,?_⟩
    have hf : (U.filter fun x => ¬c x = 1) = U.filter fun x => c x = -1 := by
      ext x
      rcases hc x with h'|h' <;> norm_num [h']
    rw [← hf]
    omega
  obtain ⟨t,ht,hcard⟩ := ht
  refine ⟨_,fun x => -(c x * t),filter_subset _ _,hcard,?_,?_⟩
  · intro x hx
    dsimp only
    rw [(mem_filter.mp hx).2,← sq,ht]
  · intro x hx y hy
    rw [hs _ hx _ (mem_filter.mp hy).1,(mem_filter.mp hy).2]

end GS.Residue
