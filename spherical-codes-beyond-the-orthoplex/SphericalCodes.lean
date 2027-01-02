import PaperStatements
import SphericalCodes.Antipodal.Minimum
import SphericalCodes.Antipodal.Strong
import SphericalCodes.Bounds.Critical
import SphericalCodes.Bounds.Exact
import SphericalCodes.Bounds.Expansion
import SphericalCodes.Bounds.Profile
import SphericalCodes.Capacity.KernelExamples
import SphericalCodes.Capacity.Theorems
import SphericalCodes.Compactness.Weak
import SphericalCodes.Constructions.Circulant
import SphericalCodes.Core.Congruence
import SphericalCodes.First.CellValues
import SphericalCodes.First.Theorems
import SphericalCodes.Growth.Theorems
import SphericalCodes.Interval.Antipodal
import SphericalCodes.Interval.First
import SphericalCodes.Interval.Gap
import SphericalCodes.Interval.Limit
import SphericalCodes.Kernel.NormLift
import SphericalCodes.Limit.Gap
import SphericalCodes.Limit.Minimum
import SphericalCodes.Pairing.Threshold
import SphericalCodes.Path.Statements
import SphericalCodes.Primes.Supply
import SphericalCodes.Reciprocal.Simplices
import SphericalCodes.Reciprocal.Statements
import SphericalCodes.Rigidity.Subset
import SphericalCodes.Sampling.Interval
import SphericalCodes.Sampling.Ordered
import SphericalCodes.Sampling.Variance
import SphericalCodes.Spectral.Defect
import SphericalCodes.Spectral.Petersen
import SphericalCodes.Spectral.Rankin
import SphericalCodes.Spectral.UnpairedExample
import SphericalCodes.Spectral.Welch

/-!
# Spherical codes beyond the orthoplex

The public statements in EndStatement and PaperStatements use labelled
vectors and signed upper bounds. This file connects them to the proofs.
The selected intermediate results expose the constructions, the full
operator limit problem and the two directions of the capacity problem.
-/

namespace SphericalCodes
open EndStatement PaperStatements SC Filter
open scoped RealInnerProductSpace Topology

/-! ## The direct problem -/

theorem theorem_1_1 : Theorem_1_1 :=
  ⟨Rigidity.twoExtraLower, Constructions.exact_orders Rigidity.twoExtraLower,
   Constructions.multiplicity, Constructions.all_orders Rigidity.twoExtraLower⟩

/-- The all-orders proof gives a stronger error term. -/
theorem all_orders_no_log : AllOrdersNoLog := two_extra_gap

theorem theorem_1_2 : Theorem_1_2 := paired_limits prime_supply

theorem theorem_1_3 : Theorem_1_3 := ⟨phase prime_supply, uniform_order prime_supply⟩

theorem corollary_1_4 : Corollary_1_4 := Profile.formula prime_supply

/-! ## Equality and stability -/

theorem theorem_3_1 : Theorem_3_1 := equality_classification

theorem proposition_3_4 : Proposition_3_4 := matching

theorem proposition_3_6 : Stability := stability

theorem stability_sharp : SharpStability := @Reciprocal.stability_sharp

theorem proposition_4_1 : Proposition_4_1 := FiniteStatements.proposition_4_1

theorem corollary_4_2 : Corollary_4_2 := FiniteStatements.corollary_4_2

theorem proposition_4_3 : Proposition_4_3 := FiniteStatements.proposition_4_3

/-! ## Fixed excess and its first minimum -/

theorem lemma_5_1 : Lemma_5_1 := by
  intro d n m b s δ x P h hs hs' hb
  exact project_span P h hs hs' hb

theorem theorem_6_1 : Limit.Theorem_6_1 := Limit.limit_and_recovery

theorem theorem_6_1_minimum : Theorem_6_1_minimum := Limit.minimum_and_limits

section
open SC.Kernel SC.First

/-- An attained minimum over kernels on the unit square, for each h. -/
theorem kernel_minimum (h : ℕ) (hh : 1 ≤ h) :
    IsLeast {c : ℝ | ∃ d a k, KernelTriple h c d a k} (Fixed.kappa h) := by
  rw [← Limit.kernel_costs]
  exact Limit.minimum h hh

theorem theorem_7_1 (D A K : Op) : Admissible 1 1 D A K ↔
    ∃ (u : Sign) (V : Op), Parameter V ∧
      u.conj D = J-K ∧ A * u.op = mixed V ∧ K = center V :=
  first_iff

theorem corollary_7_2 {m : ℕ} {V : Op} {v w : Square}
    (p : Parameter V) (hv : Represents V v) (hw : Represents (center V) w) (hm : 2 ≤ m) :
    ((∃ C D : Mat m, StochasticPair C D ∧
      ∀ i j, ValueOn v i j (m * (C i j - D i j))) ↔
      ∀ i : Fin m, ValueOn w i i 1) ∧
    ((∀ i : Fin m, ValueOn w i i 1) ↔
      (∀ i j : Fin m, ∃ c : ℝ, ValueOn v i j c) ∧ tr (center V) = 1) :=
  cell_values p hv hw hm

end

theorem theorem_7_3 : Limit.Theorem_7_3 := Limit.strong_and_gap

/-! ## The same analytic results stated on the unit interval -/

theorem theorem_6_1_interval : PaperStatements.Theorem_6_1 := SC.Interval.theorem_6_1

theorem theorem_7_1_interval : PaperStatements.Theorem_7_1 := SC.Interval.theorem_7_1

theorem corollary_7_2_interval : PaperStatements.Corollary_7_2 := SC.Interval.corollary_7_2

theorem theorem_7_3_interval : PaperStatements.Theorem_7_3 := SC.Interval.strong_and_gap

/-! ## Growing excess -/

theorem theorem_8_1 : Theorem_8_1 := by
  intro d k s x hd h
  refine ⟨fun hp => ?_,fun hn α ha hs => (Growth.pairing_half hd h hn ha hs).defect⟩
  have hz := Growth.pairing_limsup hd h hp
  exact ⟨hz.labels,hz.defect⟩

open Growth in
theorem proposition_10_1 : Proposition_10_1 := by
  intro d k m b s δ x P hd h hδ hs hm hb hl ε he
  have h' : ∀ᶠ i in atTop, Code (x i) (s i) ∧ 1 ≤ k i ∧ 0 < s i ∧ s i ≤ 1 ∧ 0 < δ i := by
    filter_upwards [h,(hs.trans_tendsto hδ).eventually_le_const zero_lt_one] with i hi hsi
    exact ⟨hi.1,hi.2.1,hi.2.2.1,hsi,hi.2.2.2⟩
  filter_upwards [full_rank_exists P hd h hδ hs hm hb hl ε he,
    full_rank P hd h' hδ hm hb hl ε he] with i hi hr
  exact ⟨⟨hi.choose⟩,hr⟩

theorem corollary_10_3 : Corollary_10_3 :=
  ⟨Growth.alternative_liminf,Growth.lower_uniform,Growth.large_excess_liminf⟩

theorem antipodal_absolute : AntipodalAbsolute :=
  Spectral.antipodal_absolute prime_supply

theorem proposition_11_1 : Proposition_11_1 :=
  fun _ _ hq hp hl hlq => Affine.affine hq hp hl hlq

/-- At the transition ceiling the total defect can be asymptotic to 2d. -/
theorem unpaired_example : UnpairedExample :=
  Spectral.Example.unpaired_example prime_supply

/-! ## Inverse bounds, the three-cell example and Appendix A -/

theorem corollary_12_1 : Corollary_12_1 := Capacity.corollary_12_1

theorem corollary_12_2 : Corollary_12_2 := Capacity.corollary_12_2 prime_supply

theorem kappa_two : Real.sqrt 2 < Fixed.kappa 2 ∧ Fixed.kappa 2 ≤ 3/2 := Capacity.kappa_two

/-- The equality of the two limiting constants is an open question.
This equivalence identifies exactly what an affirmative answer requires. -/
theorem antipodal_minimum (h : ℕ) (hh : 1 ≤ h) :
    IsLeast (Antipodal.costs h) (Antipodal.constant h) ∧
    Tendsto (fun d : ℕ => (d:ℝ)*Antipodal.optimum d (d+h)) atTop (𝓝 (Antipodal.constant h)) ∧
    Fixed.kappa h ≤ Antipodal.constant h ∧
    (Fixed.kappa h = Antipodal.constant h ↔ ∃ D, Kernel.Admissible h (Fixed.kappa h) D 0 0) :=
  ⟨Antipodal.minimum hh,Antipodal.limit hh,Antipodal.comparison hh⟩

theorem kappa_two_interval : KappaTwo := SC.Interval.kappa_two

theorem antipodal_minimum_interval : AntipodalMinimum := SC.Interval.antipodal_minimum

theorem lemma_A_1 : Lemma_A_1 := FiniteStatements.lemma_A_1

theorem lemma_A_2 : Lemma_A_2 := FiniteStatements.lemma_A_2

#print axioms theorem_1_1
#print axioms all_orders_no_log
#print axioms theorem_1_2
#print axioms theorem_1_3
#print axioms corollary_1_4
#print axioms theorem_3_1
#print axioms proposition_3_4
#print axioms proposition_3_6
#print axioms stability_sharp
#print axioms proposition_4_1
#print axioms corollary_4_2
#print axioms proposition_4_3
#print axioms lemma_5_1
#print axioms theorem_6_1
#print axioms theorem_6_1_minimum
#print axioms kernel_minimum
#print axioms theorem_7_1
#print axioms corollary_7_2
#print axioms theorem_7_3
#print axioms theorem_6_1_interval
#print axioms theorem_7_1_interval
#print axioms corollary_7_2_interval
#print axioms theorem_7_3_interval
#print axioms theorem_8_1
#print axioms proposition_10_1
#print axioms corollary_10_3
#print axioms antipodal_absolute
#print axioms proposition_11_1
#print axioms unpaired_example
#print axioms corollary_12_1
#print axioms corollary_12_2
#print axioms kappa_two
#print axioms antipodal_minimum
#print axioms kappa_two_interval
#print axioms antipodal_minimum_interval
#print axioms lemma_A_1
#print axioms lemma_A_2

end SphericalCodes
