import SphericalCodes.First.Coordinates
import SphericalCodes.First.Pointwise

/-!
# The first minimum

The declarations below are in `SC.First`.

* `cost_lower` and `antipodal` give the value one.
* `Sign.orient_iff` proves orientation invariance at arbitrary excess and cost.
* `first_iff` is Theorem 7.1 in the language of rectangle tests.
  `Parameter` describes the kernel and both sides of its pointwise cap.
  `correction_root` and `Root.is_sqrt` identify the positive square root.
* `continuous_correction`, `radial`, `Parameter.radial_cap` and `Parameter.path`
  give the continuous scaling path to the antipodal triple.
* `direct` and `direct_coordinates` obtain a common matching, labelling,
  subsequence and reciprocal limit directly from the finite Gram estimate
  for arbitrary codes with two extra points and dσ tending to one.
* `hs_identities` holds in any orientation. In the reciprocal orientation,
  `Parameter.kernels` supplies the two L² kernels. `Parameter.cap_ae`,
  `trace_defect_integral` and `trace_one_ae` give the almost-everywhere cap,
  integral formula and exact saturation criterion. `trace_defect`, `defect_grid`
  and `trace_one_iff` give the operator and finite-grid formulations.
* `cells` proves Corollary 7.2 for all equal partitions into at least two cells.
-/

