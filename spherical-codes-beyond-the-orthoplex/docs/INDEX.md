# From the paper to Lean

The numbers refer to [*Spherical Codes Beyond the Orthoplex*](../paper.pdf).
The [proof guide](PROOF.md) describes the main arguments and the
differences from the paper. Links below point to the corresponding
declarations. The public theorems are in `SphericalCodes`. Supporting
results are under `SC`, usually in a namespace matching the directory.

## Section 1. The direct problem

[EndStatement.lean](../EndStatement.lean) defines [`Code`](../EndStatement.lean#L26),
[`Feasible`](../EndStatement.lean#L29) and the signed optimum [`ρ`](../EndStatement.lean#L32).
[`feasible_rho`](../SphericalCodes/Core/Minimum.lean#L48) proves attainment. [`rankin`](../SphericalCodes/Spectral/Rankin.lean#L15)
gives [`rho_orthoplex`](../SphericalCodes/Spectral/Rankin.lean#L49) for $d\ge2$ and
[`rho_pos`](../SphericalCodes/Spectral/Rankin.lean#L62) for every positive excess in positive dimension.
[`congruent_iff_orthogonal`](../SphericalCodes/Core/Congruence.lean#L41) extends a Gram alignment to an
orthogonal map of the ambient space. [`congruent_iff_dist`](../SphericalCodes/Core/Congruence.lean#L52)
gives the equivalent distance criterion for unit vectors.
[PaperStatements.lean](../PaperStatements.lean) states the results
without importing proofs. A definition of type `Prop` gives a claim.
Its proof has that claim as its type.

| Paper | Statement | Public theorem |
|---|---|---|
| Theorem 1.1, lower bound, exact orders, multiplicity and Appendix A estimate | [`Theorem_1_1`](../PaperStatements.lean#L20) | [`theorem_1_1`](../SphericalCodes.lean#L53) |
| Theorem 1.1, error in (1.1) | [`AllOrdersNoLog`](../PaperStatements.lean#L23), error $O(d^{-7/2})$ | [`all_orders_no_log`](../SphericalCodes.lean#L58) |
| Theorem 1.2 | [`PairedLimits`](../EndStatement.lean#L90) and the minimum in Section 6 | [`theorem_1_2`](../SphericalCodes.lean#L60), [`kernel_minimum`](../SphericalCodes.lean#L96) |
| Theorem 1.3 | [`PhaseTransition`](../EndStatement.lean#L97) and [`UniformOrder`](../EndStatement.lean#L103) | [`theorem_1_3`](../SphericalCodes.lean#L62) |
| Corollary 1.4 | [`Corollary_1_4`](../PaperStatements.lean#L32) | [`corollary_1_4`](../SphericalCodes.lean#L64) |

The three-term expansion following Theorem 1.1 is
[`expansion_no_log`](../SphericalCodes/Bounds/Expansion.lean#L17).
[`expansion`](../SphericalCodes/Bounds/Expansion.lean#L38) also gives the version with $\sqrt{\log d}$.
[`critical`](../SphericalCodes/Bounds/Critical.lean#L67) gives the limit when $k/\sqrt d\to c$,
including $c=0$ without any growth hypothesis.

The constant in the proof is [`kappa`](../SphericalCodes/Fixed/Limits.lean#L21). The paired limits
determine it uniquely for every positive $h$. The profile in Corollary 1.4
uses any sequence of constants specified by the even limits.
[`splice`](../SphericalCodes/Bounds/Profile.lean#L19) covers excesses with no limit.

## Section 2. Spectral estimates and paired coordinates

| Paper | Lean argument |
|---|---|
| Lemma 2.1 | [`shift_spectrum`](../SphericalCodes/Spectral/Bounds.lean#L90), [`cube_identity`](../SphericalCodes/Spectral/Cube.lean#L72), [`poly_budget`](../SphericalCodes/Spectral/Polynomial.lean#L89), [`diagonal_bound`](../SphericalCodes/Spectral/Polynomial.lean#L105) and [`shift_tail`](../SphericalCodes/Spectral/Tail.lean#L114) give the spectrum, moments, polynomial and tail estimates. |
| Lemma 2.2 | [`collision`](../SphericalCodes/Spectral/Rows.lean#L49), [`row_concentration`](../SphericalCodes/Spectral/Rows.lean#L98) and [`defect`](../SphericalCodes/Spectral/Rows.lean#L157) give the row inequalities. |
| Corollary 2.3 | [`total_defect`](../SphericalCodes/Spectral/Defect.lean#L30) and [`defect_budget`](../SphericalCodes/Pairing/Budget.lean#L19) give the general estimates. [`finite_defect`](../SphericalCodes/Spectral/Defect.lean#L64) uses the sharper bound $147$ from Lemma 3.2. |
| Pairing and accounting | [`totalDefect_eq_offdiag`](../SphericalCodes/Pairing/Threshold.lean#L31) removes the diagonal. [`extract_threshold`](../SphericalCodes/Pairing/Threshold.lean#L64) gives the full angular range. [`Pairing`](../PaperStatements.lean#L187), [`account`](../SphericalCodes/Pairing/Basic.lean#L53) and [`budget`](../SphericalCodes/Pairing/Basic.lean#L61) keep all input labels. |
| Lemma 2.4 | [`paired_iff`](../SphericalCodes/Blocks/Schur.lean#L94) gives both directions of the Schur rank test. [`residual_gram`](../SphericalCodes/Blocks/Residual.lean#L17) identifies the residual Gram matrix. |

## Sections 3 and 4. Equality, stability and examples

The coefficient in [`Stability`](../PaperStatements.lean#L75) is optimal by
[`SharpStability`](../PaperStatements.lean#L89). For the finite classification see
[`Proposition_4_1`](../PaperStatements.lean#L130), [`Corollary_4_2`](../PaperStatements.lean#L145) and
[`Proposition_4_3`](../PaperStatements.lean#L159). The [proofs](../SphericalCodes/Reciprocal/Statements.lean)
use [`block`](../PaperStatements.lean#L113) for the full matrix and [`step`](../PaperStatements.lean#L121)
for the coloring equation.

| Paper | Lean argument |
|---|---|
| Theorem 3.1 | [`theorem_3_1`](../SphericalCodes.lean#L68) uses [`necessity`](../SphericalCodes/Rigidity/Theorems.lean#L64), [`pair_realization`](../SphericalCodes/Constructions/Pair.lean#L80), [`support_unique`](../SphericalCodes/Constructions/Support.lean#L96) and [`finite_grams`](../SphericalCodes/Bounds/Exact.lean#L43). [`compatible_unique`](../SphericalCodes/Constructions/Support.lean#L64) allows unused edges in a common coloring. Also see [`exact_iff`](../SphericalCodes/Bounds/Exact.lean#L13) and [`pairs_finite`](../SphericalCodes/Bounds/Exact.lean#L23). |
| Geometry of equality | [`simplices`](../SphericalCodes/Reciprocal/Simplices.lean#L76), [`simplex_duality`](../SphericalCodes/Reciprocal/Simplices.lean#L99) and [`simplex_polar`](../SphericalCodes/Reciprocal/Simplices.lean#L123) give affine independence, centering, spanning and duality. |
| Lemma 3.2 | [`normalized`](../SphericalCodes/Spectral/Finite.lean#L65) and [`charge_bound`](../SphericalCodes/Rigidity/Initial.lean#L29) bound the normalized defect. |
| Lemma 3.3 | [`circle_subset`](../SphericalCodes/Rigidity/Subset.lean#L69) applies the weighted circle argument to disjoint pairs among the original labels. |
| Proposition 3.4 | [`perfectMatching`](../SphericalCodes/Rigidity/Theorems.lean#L15) covers $0<(d+2)s\le1+10^{-11}$. [`proposition_3_4`](../SphericalCodes.lean#L70) specializes to $s=1/(d+2)$. |
| Lemma 3.5 | [`exact_mass`](../SphericalCodes/Rigidity/PaperMass.lean#L34) collects the mass estimates. [`classify`](../SphericalCodes/Rigidity/Classification.lean#L166) identifies the equality blocks. |
| Proposition 3.6 | [`stableMatching`](../SphericalCodes/Rigidity/Theorems.lean#L137) gives $C=2\cdot10^9$. [`proposition_3_6`](../SphericalCodes.lean#L72) proves [`Stability`](../PaperStatements.lean#L75). [`stability_sharp`](../SphericalCodes.lean#L74) rules out every smaller limiting coefficient, even allowing a different matching. |
| Proposition 4.1 | [`proposition_4_1`](../SphericalCodes.lean#L76), [`dictionary`](../SphericalCodes/Reciprocal/Dictionary.lean#L78), [`gram_equality`](../SphericalCodes/Reciprocal/Construction.lean#L20), [`half`](../SphericalCodes/Reciprocal/Construction.lean#L97) and [`sharpness`](../SphericalCodes/Reciprocal/Construction.lean#L111) give the Gram, dictionary and exact error. |
| Corollary 4.2 | [`corollary_4_2`](../SphericalCodes.lean#L78) uses [`stableGram`](../SphericalCodes/Reciprocal/StableGram.lean#L45) and [`simultaneous`](../SphericalCodes/Reciprocal/Optimal.lean#L20). For the two $O(m^{-3/2})$ errors with one matching in Section 4.6 see [`optimal`](../SphericalCodes/Reciprocal/Optimal.lean#L56) and [`optimal_small`](../SphericalCodes/Reciprocal/Optimal.lean#L102). |
| Proposition 4.3 | [`fixed`](../SphericalCodes/Reciprocal/FixedPoint.lean#L89) and [`proposition_4_3`](../SphericalCodes.lean#L80) give the unique symmetric fixed point and the row-sum test. [`transitive`](../SphericalCodes/Reciprocal/Transitive.lean#L32) treats the graph corollary. |
| Lemma 4.4 | [`twins`](../SphericalCodes/Reciprocal/Twins.lean#L31), [`different_classes`](../SphericalCodes/Reciprocal/Twins.lean#L53), [`isometry_iff`](../SphericalCodes/Reciprocal/Isometry.lean#L79) and [`classification`](../SphericalCodes/Reciprocal/Labelled.lean#L63) give the isometry criterion, including interchange of the two colors. |
| Lemma 4.5 | [`char_row`](../SphericalCodes/Constructions/Character.lean#L31), [`char_transpose`](../SphericalCodes/Constructions/Character.lean#L37) and [`char_mul_transpose`](../SphericalCodes/Constructions/Character.lean#L84) give the finite-field identities. |

[`paley_pair`](../SphericalCodes/Constructions/Paley.lean#L118) and [`repeated_pair`](../SphericalCodes/Constructions/Repeat.lean#L83)
supply [`exact_orders`](../SphericalCodes/Constructions/Exact.lean#L159). The progression argument uses
[`large_prime_sum`](../SphericalCodes/Constructions/Divergence.lean#L93), [`many_of_divisors`](../SphericalCodes/Constructions/Exact.lean#L164)
and [`multiplicity`](../SphericalCodes/Constructions/Density.lean#L112). The five-cycle interpolation is
[`five_interval`](../SphericalCodes/Reciprocal/Five.lean#L23). [Petersen.lean](../SphericalCodes/Spectral/Petersen.lean)
computes the Petersen configuration. The optimality and uniqueness result
of Bachoc and Vallentin is cited in the paper.

For the other families see [`pair_iff`](../SphericalCodes/Reciprocal/Regular.lean#L103),
[`symplectic`](../SphericalCodes/Reciprocal/Symplectic.lean#L60) and [`projective`](../SphericalCodes/Reciprocal/Projective.lean#L65).
[`nonuniform`](../SphericalCodes/Reciprocal/Projective.lean#L70), [`order_42`](../SphericalCodes/Reciprocal/Projective.lean#L92) and
[`outside_prime_powers`](../SphericalCodes/Reciprocal/Projective.lean#L107) verify the example with
84 points in dimension 41. Its assertion is feasibility at $1/43$.
The large-dimensional lower bound begins at $10^6$.

## Sections 5 and 6. Projection, limits and recovery

[`Lemma_5_1`](../PaperStatements.lean#L249) and [`Theorem_6_1`](../PaperStatements.lean#L392) state the
finite and interval results directly. [`theorem_6_1_interval`](../SphericalCodes.lean#L121)
proves all parts for both parities. The following links also give the
operator versions used within the proof.

| Paper | Lean argument |
|---|---|
| Lemma 5.1 | [`lemma_5_1`](../SphericalCodes.lean#L84) constructs [`Projected`](../PaperStatements.lean#L209), including the selected labels, rank, weights and projection loss when $0<s\le0.01$ and $bs\le0.01$. See [`remaining`](../SphericalCodes/Pairing/Projected.lean#L12) and [`loss_le`](../SphericalCodes/Pairing/Projected.lean#L20) for the dimension and uniform bound. |
| Theorem 6.1, input | [`from_codes`](../SphericalCodes/Limit/Theorems.lean#L37) starts from arbitrary codes. [`Sample`](../PaperStatements.lean#L231) records the matching and projection. [`Regime`](../SphericalCodes/Limit/Defs.lean#L24) specifies the two limits. |
| Theorem 6.1, forward | [`limit`](../SphericalCodes/Limit/Forward.lean#L95) and [`forward`](../SphericalCodes/Limit/Forward.lean#L67) give all fields of [`Conclusion`](../SphericalCodes/Limit/Forward.lean#L20), using [`transfer`](../SphericalCodes/Residual/Transfer.lean#L42) on the fixed complement, [`limit_schur`](../SphericalCodes/Residual/Limit.lean#L68), [`strong_of_trace`](../SphericalCodes/Trace/Strong.lean#L107) and [`trace_loss`](../SphericalCodes/Trace/Loss.lean#L82). |
| Theorem 6.1, reverse | [`eventually_table`](../SphericalCodes/Recovery/Recover.lean#L65) and [`strong`](../SphericalCodes/Repeat/Strong.lean#L35) give strong recovery at all sufficiently large dimensions, for either parity. |
| Theorem 6.1, minimum | [`theorem_6_1`](../SphericalCodes.lean#L88) includes the same [`common_limits`](../SphericalCodes/Bounds/Limits.lean#L19) as Theorem 1.2. [`kernel_costs`](../SphericalCodes/Limit/Theorems.lean#L25) identifies the sets of feasible costs in [`kernel_minimum`](../SphericalCodes.lean#L96). |
| Lemma 6.2 | [`clip_center`](../SphericalCodes/Blocks/Clip.lean#L96) and [`projected_clip`](../SphericalCodes/Blocks/Limit.lean#L13) give the clipping estimates. [`changes`](../SphericalCodes/Blocks/Errors.lean#L110) and [`clipped_four`](../SphericalCodes/Blocks/Errors.lean#L120) use one common error. It goes to zero by [`error`](../SphericalCodes/Limit/Scale.lean#L107). |
| Lemma 6.3 | [`simultaneous_weak`](../SphericalCodes/Compactness/Weak.lean#L25) uses one permutation per order and one subsequence for the whole list. |
| Lemma 6.4 | [`ordered`](../SphericalCodes/Sampling/Ordered.lean#L123) and [`ordered_single`](../SphericalCodes/Sampling/Ordered.lean#L112) handle sampling in order. See also [`mean_square`](../SphericalCodes/Sampling/Ordered/Moment.lean#L51) and [`variance_difference`](../SphericalCodes/Sampling/Variance.lean#L108). |
| Lemma 6.5 | [`uniform_continuous`](../SphericalCodes/Sampling/Functional.lean#L29), [`uniform_interval`](../SphericalCodes/Sampling/Interval.lean#L116) and [`uniform_extensions`](../SphericalCodes/Sampling/Interval.lean#L127) include all pairs of sample indices, including the diagonal. |
| Proposition 6.6, finite bound | [`Table`](../SphericalCodes/Fixed/Setup.lean#L40) gives the cells and signs. [`Table.recover`](../SphericalCodes/Fixed/Repeat.lean#L224) gives the bound $c/(d-2t)$ for $d>2t$. |
| Proposition 6.6, infimum and recovery | [`kappa`](../SphericalCodes/Fixed/Limits.lean#L21) is the table infimum. [`paired`](../SphericalCodes/Fixed/Limits.lean#L98) gives both limits. [`eventually_table_with_opposites`](../SphericalCodes/Recovery/Recover.lean#L32) approximates each triple on every sufficiently fine equal grid and preserves opposites when $A=K=0$. |
| Section 6.6 | [`approx_exists`](../SphericalCodes/Pairing/Approx.lean#L75), [`partition`](../SphericalCodes/Fixed/Energy.lean#L231) and [`compress`](../SphericalCodes/Fixed/Compression.lean#L141) give the finite proof via the endpoint Grams. |

In [`Preparation`](../PaperStatements.lean#L361) the samples agree with the actual input
codes on a tail. [`Grid`](../PaperStatements.lean#L330) gives the three kernel values on
each rectangle, and [`grid_iff`](../SphericalCodes/Interval/Grid.lean#L32) identifies their operators.
[`Compactness`](../PaperStatements.lean#L371) allows one common reordering on a subsequence.
[`AllLimits`](../PaperStatements.lean#L378) gives [`Conclusion`](../PaperStatements.lean#L354) on any
aligned sequence with the prescribed limits. [`Recovery`](../PaperStatements.lean#L383)
requires strong convergence in all three blocks. See [`compactness`](../SphericalCodes/Interval/Limit.lean#L45),
[`all_limits`](../SphericalCodes/Interval/Limit.lean#L40) and [`recovery`](../SphericalCodes/Interval/Limit.lean#L58).

For the explicit statement of the minimum, see [`FeasibleCost`](../PaperStatements.lean#L294)
and [`Theorem_6_1_minimum`](../PaperStatements.lean#L320). The proof
[`theorem_6_1_minimum`](../SphericalCodes.lean#L90) uses [`feasible_iff`](../SphericalCodes/Limit/Minimum.lean#L11)
and [`schur_iff`](../SphericalCodes/Interval/Bridge.lean#L81) to pass between the projection and
pseudoinverse descriptions. [`traceSet_eq`](../SphericalCodes/Interval/Bridge.lean#L127) compares the
sets of finite orthonormal sums before taking their suprema.

The operator definitions are in [Kernel/Defs.lean](../SphericalCodes/Kernel/Defs.lean).
[`HS.represents`](../SphericalCodes/Kernel/Correspondence.lean#L29), [`Represents.apply_ae`](../SphericalCodes/Kernel/Integral.lean#L13),
[`norm_lift_eq`](../SphericalCodes/Kernel/NormLift.lean#L10), [`four_iff`](../SphericalCodes/Kernel/Admissible.lean#L57) and
[`admissible_iff`](../SphericalCodes/Kernel/Admissible.lean#L93) connect them to bounded measurable kernels
on the unit square. [`Represents.strong_iff`](../SphericalCodes/Kernel/Correspondence.lean#L23) and
[`Represents.weak_iff`](../SphericalCodes/Kernel/Correspondence.lean#L56) identify the two notions of
convergence with their $L^2$ counterparts.
[`intervals_admissible`](../SphericalCodes/Capacity/KernelExamples.lean#L46) gives
the projection onto $h$ intervals.

## Section 7. The first minimum and the second-order gap

| Interval statement | Public theorem | Link to the operator proof |
|---|---|---|
| [`Theorem_7_1`](../PaperStatements.lean#L414) | [`theorem_7_1_interval`](../SphericalCodes.lean#L123) | [`orientation_iff`](../SphericalCodes/Interval/FirstSigns.lean#L65), [`reciprocal_iff`](../SphericalCodes/Interval/FirstParameter.lean#L30) |
| [`Corollary_7_2`](../PaperStatements.lean#L423) | [`corollary_7_2_interval`](../SphericalCodes.lean#L125) | [`corollary_7_2`](../SphericalCodes/Interval/First.lean#L41) |
| [`Theorem_7_3`](../PaperStatements.lean#L476) | [`theorem_7_3_interval`](../SphericalCodes.lean#L127) | [`maximum_eq`](../SphericalCodes/Interval/Gap.lean#L18), [`gap_bound`](../SphericalCodes/Interval/Gap.lean#L52), [`gap_sharp`](../SphericalCodes/Interval/Gap.lean#L81) |

[`Reciprocal`](../PaperStatements.lean#L404) expresses the positive square root and the
pointwise bound. [`ConvergenceCriterion`](../PaperStatements.lean#L446),
[`GapBound`](../PaperStatements.lean#L454) and [`SharpGap`](../PaperStatements.lean#L467) use the
norm in the space of square-integrable kernels and the trace defined
by [`traceSet`](../PaperStatements.lean#L305).

| Paper | Lean argument |
|---|---|
| Projection and strictness | [`Admissible.rank_bound`](../SphericalCodes/Limit/Projection.lean#L128) and [`Admissible.strict`](../SphericalCodes/Limit/Projection.lean#L147) use the finite estimates in [`lower`](../SphericalCodes/Fixed/Defect.lean#L98) and [`kappa_strict`](../SphericalCodes/Fixed/Strict.lean#L76). The quantitative [`obstruction`](../SphericalCodes/Fixed/Strict.lean#L45) uses [explicit error bounds](../SphericalCodes/Fixed/Errors.lean). |
| Theorem 7.1 | [`theorem_7_1`](../SphericalCodes.lean#L101) gives both directions with [`Sign`](../SphericalCodes/First/Sign.lean#L10) and [`Parameter`](../SphericalCodes/First/Reciprocal.lean#L41). See [`correction_root`](../SphericalCodes/First/Reciprocal.lean#L16), [`Parameter.cap_ae`](../SphericalCodes/First/Pointwise.lean#L26) and [`Parameter.path`](../SphericalCodes/First/Continuity.lean#L43). |
| Direct finite proof and trace | [`direct_coordinates`](../SphericalCodes/First/Coordinates.lean#L58) gives the reciprocal limit from nearly optimal two-extra-point codes. [`trace_defect_integral`](../SphericalCodes/First/Pointwise.lean#L44) and [`trace_one_ae`](../SphericalCodes/First/Pointwise.lean#L57) give the integral identity and saturation criterion. |
| Corollary 7.2 | [`corollary_7_2`](../SphericalCodes.lean#L106) uses [`cell_values`](../SphericalCodes/First/CellValues.lean#L156) on rectangles of positive measure. |
| Theorem 7.3 | [`theorem_7_3`](../SphericalCodes.lean#L117) combines [`convergence_criterion`](../SphericalCodes/Limit/Gap.lean#L47), [`gap_bound`](../SphericalCodes/Limit/Gap.lean#L55) and [`gap_sharp`](../SphericalCodes/Limit/Gap.lean#L70). [`maximum_spec`](../SphericalCodes/Gap/Maximum.lean#L22) uses the actual maximum. |
| Examples | [`sharpness`](../SphericalCodes/Sharpness/Theorem.lean#L44) attains the gap at each trace. [`paley`](../SphericalCodes/Discrepancy/Theorem.lean#L18) shows loss of strong convergence under every common relabeling and passage to a subsequence. |

## Sections 8–11. The change of scale

The two construction statements [`AntipodalAbsolute`](../PaperStatements.lean#L538) and
[`UnpairedExample`](../PaperStatements.lean#L553) distinguish small absolute products
from a small signed ceiling with large total defect.

| Paper | Lean argument |
|---|---|
| Theorem 8.1 | [`theorem_8_1`](../SphericalCodes.lean#L131) uses [`pairing_limsup`](../SphericalCodes/Growth/Theorems.lean#L17) and [`pairing_half`](../SphericalCodes/Growth/Sequences.lean#L109). [`psi_limit`](../SphericalCodes/Growth/Parameter.lean#L28) gives the limit $16\alpha^4$. |
| Lemma 8.2 | [`walk_lower`](../SphericalCodes/Spectral/Entry.lean#L16) and [`entry_fourth`](../SphericalCodes/Spectral/Entry.lean#L67) bound the fourth powers on the unpaired block. |
| Lemma 8.3 | [`cross_terms`](../SphericalCodes/Growth/CrossTerms.lean#L65) controls all three terms with constant $300$ and $T=d^{1/8}$. |
| Proposition 8.4 | [`few`](../SphericalCodes/Spectral/Few.lean#L63) gives the fixed-cutoff count. [`Paired`](../SphericalCodes/Growth/Sequences.lean#L40) includes the resulting little-$o$ estimate. |
| Section 9 | [`spectral_center`](../SphericalCodes/Growth/CenterSpectrum.lean#L131), [`entry_center`](../SphericalCodes/Growth/CenterEntries.lean#L51), [`exceptional`](../SphericalCodes/Growth/Exceptional.lean#L96), [`joint_frame`](../SphericalCodes/Growth/Frame.lean#L134) and [`control`](../SphericalCodes/Growth/Control.lean#L78) lead to the finite implication [`pairing`](../SphericalCodes/Growth/Threshold.lean#L114). |
| Proposition 10.1 | [`proposition_10_1`](../SphericalCodes.lean#L138) proves [`Proposition_10_1`](../PaperStatements.lean#L511) for every allowed projection, using the full [`nullity`](../PaperStatements.lean#L506). See [`projected_rank_full`](../SphericalCodes/Growth/Pairs.lean#L65) and [`full_rank`](../SphericalCodes/Growth/FiniteLower.lean#L77). |
| Lemma 10.2 | [`majorant`](../SphericalCodes/Growth/Projection.lean#L23) includes the cases of rank zero or a zero upper bound. |
| Corollary 10.3 | [`corollary_10_3`](../SphericalCodes.lean#L147) includes the liminf alternative, the uniform lower bound and the large-excess consequence. |
| Antipodal branch | [`antipodal_absolute`](../SphericalCodes.lean#L150) uses [`upper_absolute`](../SphericalCodes/Spectral/Complement.lean#L105). The matching lower bound for opposite pairs is [`welch_antipodal`](../SphericalCodes/Spectral/Welch.lean#L68). |
| Proposition 11.1 | [`proposition_11_1`](../SphericalCodes.lean#L153) uses the vectors in [`construction`](../SphericalCodes/Affine/Construction.lean#L105). [`profile_upper`](../SphericalCodes/Affine/Theorems.lean#L53) and [`uniform_upper`](../SphericalCodes/Affine/Theorems.lean#L86) include the padding and rounding. |
| Transition ceiling | [`unpaired_example`](../SphericalCodes.lean#L157) gives codes of total defect asymptotic to $2d$ when the rescaled ceiling tends to $1/2$. |

[`prime_supply`](../SphericalCodes/Primes/Supply.lean#L31) proves the prime-interval input used by
both upper branches. [`phase`](../SphericalCodes/Bounds/Transition.lean#L51) and
[`uniform_order`](../SphericalCodes/Bounds/Transition.lean#L77) complete Theorem 1.3.

## Section 12. Capacity and the limiting constants

[`Corollary_12_1`](../PaperStatements.lean#L589) and [`Corollary_12_2`](../PaperStatements.lean#L602)
use [`capacity`](../PaperStatements.lean#L568), [`excess`](../PaperStatements.lean#L571) and
[`boundary`](../PaperStatements.lean#L578). The three-cell bound [`KappaTwo`](../PaperStatements.lean#L632)
and Corollary 12.3, [`AntipodalMinimum`](../PaperStatements.lean#L643), are proved by
[`kappa_two_interval`](../SphericalCodes.lean#L177) and [`antipodal_minimum_interval`](../SphericalCodes.lean#L179).
The second compares the signed and absolute problems using the same
admissible kernels.

| Paper | Lean argument |
|---|---|
| Corollary 12.1 | [`corollary_12_1`](../SphericalCodes.lean#L162) bundles [`le_excess_iff_rho`](../SphericalCodes/Capacity/Basic.lean#L71), [`bounded_jump`](../SphericalCodes/Capacity/Jump.lean#L46) and [`exact_jump`](../SphericalCodes/Capacity/Jump.lean#L73). [`one_extra_smaller`](../SphericalCodes/Capacity/One.lean#L15) gives the $1/(d+3)$ construction for $d\ge16$. |
| Corollary 12.2 | [`corollary_12_2`](../SphericalCodes.lean#L164) uses [`inverse_slow`](../SphericalCodes/Capacity/Inverse.lean#L120), [`profile`](../SphericalCodes/Capacity/Profile.lean#L14), [`below`](../SphericalCodes/Capacity/Profile.lean#L91), [`critical`](../SphericalCodes/Capacity/Profile.lean#L99) and [`above`](../SphericalCodes/Capacity/Profile.lean#L124). See also [`boundary_error`](../SphericalCodes/Capacity/Boundary.lean#L109). |
| Three-cell example | [`threeCells_admissible`](../SphericalCodes/Capacity/KernelExamples.lean#L74), [`threeCells_multiplicity`](../SphericalCodes/Capacity/KernelExamples.lean#L115) and [`kappa_two`](../SphericalCodes.lean#L166) give $\sqrt 2<\kappa_2\le 3/2$. |
| Corollary 12.3 | [`forward`](../SphericalCodes/Antipodal/Forward.lean#L83), [`strong`](../SphericalCodes/Antipodal/Strong.lean#L40) and [`antipodal_minimum`](../SphericalCodes.lean#L170) identify the restricted limit with the minimum for $A=K=0$. Whether $\kappa_h=a_h$ for all $h$ remains open. |

## Section 13. Formal verification

The [verification guide](VERIFYING.md) covers the independent comparison
of 30 public theorem types and kernel replay of all 37 exported theorems
and the local declarations they use.

## Appendix A. Balanced sign paths

Both statements use [`SignPath`](../PaperStatements.lean#L668). The
[matrix proofs](../SphericalCodes/Path/Statements.lean) derive an
explicit circulant solution of the coloring equation.

| Paper | Statement | Public theorem |
|---|---|---|
| Lemma A.1 | [`Lemma_A_1`](../PaperStatements.lean#L681) | [`lemma_A_1`](../SphericalCodes.lean#L181) |
| Lemma A.2 | [`Lemma_A_2`](../PaperStatements.lean#L685) | [`lemma_A_2`](../SphericalCodes.lean#L183) |

Lemma A.1 combines [`walk`](../SphericalCodes/Path/Walk.lean#L51) and
[`error_small`](../SphericalCodes/Path/Scales.lean#L23). See [`Walk`](../SphericalCodes/Path/Walk.lean#L18), [`Walk.common`](../SphericalCodes/Path/Walk.lean#L27)
and [`trace_cube`](../SphericalCodes/Path/Walk.lean#L33) for the sign, swap, operator, correlation and
endpoint conditions. Lemma A.2 uses [`balance_on_walk`](../SphericalCodes/Path/Theorems.lean#L23)
for the exact coloring fixed point on that path.

## Appendix B. An estimate without the logarithmic factor

The [proof guide for Appendix B](ALL_ORDERS.md) follows the construction
of Proposition B.1. [`sign_route`](../SphericalCodes/Constructions/Endpoints.lean#L52)
controls correlations at the changed offsets. [`balanced_on_route`](../SphericalCodes/Constructions/Balanced.lean#L20)
bounds the centering correction. [`circulant_admissible`](../SphericalCodes/Constructions/Circulant.lean#L34)
and [`circulant_diagonal`](../SphericalCodes/Constructions/Circulant.lean#L61)
give the diagonal estimate. [`upper_no_log`](../SphericalCodes/Constructions/AllOrders.lean#L14)
gives (B.1). The last row-sum estimate is [`coloring_on_route`](../SphericalCodes/Constructions/ColoringBalance.lean#L142).
