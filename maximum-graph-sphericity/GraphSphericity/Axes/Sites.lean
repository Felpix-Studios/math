import GraphSphericity.Axes.Signs

/-!
# Coordinates on two orthogonal families of axes

The first coordinates correspond to pairs, the second to singletons.
The distance test uses threshold √2 before the final rescaling.
-/

noncomputable section
namespace GS.Axes
open EndStatement

abbrev Site (I X : Type) := (I → ℝ) × (X → ℝ)

namespace Site
variable {I X : Type} [Fintype I] [Fintype X]

def dot (z t : Site I X) := z.1 ⬝ᵥ t.1 + z.2 ⬝ᵥ t.2
def test (z t : Site I X) := 1 - (dot z z + dot t t) / 2 + dot z t

lemma test_comm (z t : Site I X) : test z t = test t z := by
  rw [test,test,add_comm (dot z z),show dot z t = dot t z by
    rw [dot,dot,dotProduct_comm z.1,dotProduct_comm z.2]]

variable {D : ℕ} (e : Fin D ≃ I ⊕ X)

def point (z : Site I X) : Space D :=
  WithLp.toLp 2 fun i => Sum.elim z.1 z.2 (e i) / Real.sqrt 2

lemma dist_test (z t : Site I X) : test z t = 1 - dist (point e z) (point e t)^2 := by
  have hs : dist (point e z) (point e t)^2 =
      ∑ i : I ⊕ X, (Sum.elim z.1 z.2 i - Sum.elim t.1 t.2 i)^2 / 2 := by
    rw [dist_eq_norm_sub,EuclideanSpace.real_norm_sq_eq]
    refine Fintype.sum_equiv e _ _ fun i => ?_
    change (Sum.elim z.1 z.2 (e i) / Real.sqrt 2 - Sum.elim t.1 t.2 (e i) / Real.sqrt 2)^2 = _
    rw [← sub_div,div_pow,Real.sq_sqrt (by norm_num)]
  have hd {J : Type} [Fintype J] (x y : J → ℝ) :
      ∑ j, (x j - y j)^2 / 2 = (x ⬝ᵥ x + y ⬝ᵥ y) / 2 - x ⬝ᵥ y := by
    simp only [dotProduct,← Finset.sum_add_distrib,Finset.sum_div,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hs,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,hd,test,dot]
  ring

lemma compare {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    {z t : Site I X} (h : 0 < sign G x y * test z t) :
    (G.Adj x y → dist (point e z) (point e t) < 1) ∧
    (¬G.Adj x y → 1 < dist (point e z) (point e t)) := by
  rw [dist_test e,sign] at h
  constructor
  · intro hxy
    rw [if_pos hxy] at h
    nlinarith
  · intro hxy
    rw [if_neg hxy] at h
    nlinarith [dist_nonneg (x := point e z) (y := point e t)]

end Site
end GS.Axes
