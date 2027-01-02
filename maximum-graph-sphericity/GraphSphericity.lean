import PaperStatements
import GraphSphericity.Core.Consequences
import GraphSphericity.Core.Dichotomy

/-!
# Maximum sphericity of a graph on a given number of vertices

The theorem statements use only the definitions in EndStatement and
PaperStatements. The upper bound constructs distinct sites for every
graph. The lower bound uses a projection of the balanced biclique and
the odd spherical code estimate, both proved here in all dimensions.
-/

namespace GraphSphericity
open EndStatement PaperStatements GS

/-! ## The extremal problem -/

theorem maximum : Maximum := Core.maximum

theorem balanced : Balanced := Core.balanced

theorem universal : Universal := Core.universal

theorem theorem_1_1 : Theorem_1_1 := Core.main

theorem theorem_1_2 : Theorem_1_2 := Core.odd_bound

theorem strict_iff : StrictEquivalence := fun _ _ => Core.strict_iff

theorem attainment : Attainment := Core.attainment

theorem upper : Upper := Core.upper

theorem lower : Lower := Core.lower

theorem extension : Extension := Core.extension

theorem one_vertex : OneVertex := Core.one_vertex

theorem dichotomy : Dichotomy := Core.dichotomy universal

/-! ## Sharing coordinates -/

theorem lemma_2_1 : Lemma_2_1 := by
  classical
  intro V inst G m p S e ep es σ tri conflict a h r hr hf
  apply Core.shared G p S e ep es h r hr
  intro i hi
  refine le_trans ?_ (hf i hi)
  exact Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h => h)

/-! ## Projection of a complete bipartite graph -/

theorem lemma_3_1 : Lemma_3_1 := by
  intro E ι inst inst' inst'' fin y t
  exact Time.move y t

theorem lemma_3_2 : Lemma_3_2 :=
  fun _ _ _ hp hq hn => Lorentz.projection hp hq hn

theorem code_dimension : CodeDimension := fun _ _ => Core.code_dimension

/-! ## The odd spherical code estimate -/

theorem weighted_cut : WeightedCut := by
  intro ι inst t P hP
  exact Midpoint.two_sided_cut P (Matrix.isHermitian_iff_isSymm.mpr hP)

theorem lemma_4_1 : Lemma_4_1 := by
  intro d M m p hp h12 hdp C b ν L v α F E P hs h₀ hC hq e x y c hc hx hy hz
  let R : Midpoint.Matching P b M m := ⟨e,hc,hx,hy,hz⟩
  exact Loss.budget hp h12 hdp hs h₀ hC hq R

#print axioms maximum
#print axioms balanced
#print axioms universal
#print axioms theorem_1_1
#print axioms theorem_1_2
#print axioms strict_iff
#print axioms attainment
#print axioms upper
#print axioms lower
#print axioms extension
#print axioms one_vertex
#print axioms dichotomy
#print axioms lemma_2_1
#print axioms lemma_3_1
#print axioms lemma_3_2
#print axioms code_dimension
#print axioms weighted_cut
#print axioms lemma_4_1

end GraphSphericity
