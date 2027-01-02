import SphericalCodes.Rigidity.PaperMass
import SphericalCodes.Reciprocal.Schur
import SphericalCodes.Reciprocal.Transitive
import SphericalCodes.Reciprocal.Five
import SphericalCodes.Reciprocal.Symplectic
import SphericalCodes.Reciprocal.Projective
import SphericalCodes.Reciprocal.Simplex

/-!
# Reciprocal matrices and exact examples

The declarations below are in `SC.Reciprocal`.

* `construction` proves Proposition 4.1, including attainment of the ceiling.
  `dictionary`, `to_pair`, `from_pair` and `gram_equality` identify equality.
  `half`, `schur`, `kernel_iff` and `sharpness` give the paired formulas.
  `radial` and `admissible_scale` control scaling toward zero.
* `stableGram` and `simultaneous` prove Corollary 4.2 with explicit constants.
  For every optimizer, `optimal` and `optimal_small` control both errors
  for the same matching. They use the stronger all-orders construction.
* `Coloring.test` proves Proposition 4.3. `Coloring.transitive` covers
  vertex-transitive self-complementary graphs.
* `twins`, `different_classes` and `isometry_iff` prove Lemma 4.4.
  `classification` applies it on the original labels to all equality codes
  in the range of the lower bound.
* `intrinsic` recovers the matching for any reciprocal code of order at least
  nine. `five_interval` realizes each intermediate ceiling with equality
  in the stability estimate. `simplex_sharpness` and `stability_sharp`
  show that no matching can improve the coefficient on a signed simplex.
  `Regular.pair_iff` tests constant weights.
  `symplectic` and `projective` give the two further exact families.
  `nonuniform`, `order_42` and `outside_prime_powers` verify the example
  outside the prime-power criterion.

The character identity, repetition and multiplicity are proved in
`SC.Constructions`. The exact mass estimates of Lemma 3.5 are collected in
`SC.Rigidity.Pair.exact_mass`.
-/
