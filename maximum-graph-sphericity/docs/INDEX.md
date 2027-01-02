# From the paper to Lean

The numbering follows [*Maximum sphericity of a graph on a given number
of vertices*](../paper.pdf). The declarations in [EndStatement.lean](../EndStatement.lean)
and [PaperStatements.lean](../PaperStatements.lean) can be read before
the proofs. [GraphSphericity.lean](../GraphSphericity.lean) proves
the claims. Follow the links below for supporting results in `GS`.
The [proof guide](PROOF.md) explains the main steps.

## Section 1. The answer and its sharpness

A point in dimension $d$ has type [`Space`](../EndStatement.lean#L16) `d`. The ordinary
definition uses [`Represents`](../EndStatement.lean#L18), with edge lengths at most one.
The strict convention is [`Strict`](../EndStatement.lean#L22). Both require distinct
sites. [`sphericity`](../EndStatement.lean#L28) takes the natural infimum over ordinary
representations. The graph [`biclique`](../EndStatement.lean#L33) uses the two parts
of Mathlib's `completeBipartiteGraph`. The answer is [`bound`](../EndStatement.lean#L31).

| Claim | Statement | Proof |
|---|---|---|
| Theorem 1.1, both formulas | [`Theorem_1_1`](../PaperStatements.lean#L15) | [`theorem_1_1`](../GraphSphericity.lean#L25) |
| Maximum over all graphs | [`Maximum`](../EndStatement.lean#L35) | [`maximum`](../GraphSphericity.lean#L19) |
| Balanced biclique | [`Balanced`](../EndStatement.lean#L39) | [`balanced`](../GraphSphericity.lean#L21) |
| Least dimension for every graph | [`Universal`](../EndStatement.lean#L43) | [`universal`](../GraphSphericity.lean#L23) |
| Short and long assignments to unordered pairs | [`Dichotomy`](../PaperStatements.lean#L70) | [`dichotomy`](../GraphSphericity.lean#L41) |
| Two threshold conventions | [`StrictEquivalence`](../PaperStatements.lean#L26) | [`strict_iff`](../GraphSphericity.lean#L29) |
| Existence of a minimum under both conventions | [`Attainment`](../PaperStatements.lean#L29) | [`attainment`](../GraphSphericity.lean#L31) |
| Any one-vertex extension at $N=4k+3$ | [`Extension`](../PaperStatements.lean#L43) | [`extension`](../GraphSphericity.lean#L37) |
| One vertex in dimension zero | [`OneVertex`](../PaperStatements.lean#L66) | [`one_vertex`](../GraphSphericity.lean#L39) |
| Theorem 1.2, strict odd code bound | [`Theorem_1_2`](../PaperStatements.lean#L24), [`OddBound`](../EndStatement.lean#L49) | [`theorem_1_2`](../GraphSphericity.lean#L27) |

[`induced_le`](../GraphSphericity/Core/Maximum.lean#L12) proves monotonicity for induced subgraphs,
and [`comap_eq`](../GraphSphericity/Core/Maximum.lean#L19) gives invariance under relabeling.
[`dichotomy_iff`](../GraphSphericity/Core/Dichotomy.lean#L14) works separately in each dimension.
For the numerical values, the comparison with $N-2$ and equal part sizes
see [`small_orders`](../GraphSphericity/Core/Consequences.lean#L8), [`below_order_bound`](../GraphSphericity/Core/Consequences.lean#L11)
and [`equal_parts`](../GraphSphericity/Core/Consequences.lean#L16).

## Section 2. The upper bound

| Claim | Statement | Proof |
|---|---|---|
| Lemma 2.1, sharing axes | [`Lemma_2_1`](../PaperStatements.lean#L79) | [`lemma_2_1`](../GraphSphericity.lean#L45) |
| A strict representation of every graph | [`Upper`](../PaperStatements.lean#L34) | [`upper`](../GraphSphericity.lean#L33) |

| Step | Lean argument |
|---|---|
| Signs and conflicts | [`triangle`](../GraphSphericity/Axes/Defs.lean#L14), [`conflict`](../GraphSphericity/Axes/Defs.lean#L16), [`conflict_iff`](../GraphSphericity/Axes/Signs.lean#L55) and [`residual`](../GraphSphericity/Axes/Defs.lean#L26) describe the single condition on two axes. |
| Generic displacements | [`Controls`](../GraphSphericity/Axes/Generic.lean#L49) and [`Controls.extend`](../GraphSphericity/Axes/Generic.lean#L77) allow interpolation on any set of enough columns. [`rows`](../GraphSphericity/Axes/Rows.lean#L55), [`split_row`](../GraphSphericity/Axes/Signs.lean#L78) and [`displacements`](../GraphSphericity/Axes/Displacements.lean#L23) choose the signed rows. |
| Four entries | [`table`](../GraphSphericity/Axes/Tables.lean#L84) solves one table. [`corrections`](../GraphSphericity/Axes/Corrections.lean#L13) chooses the coefficients on all axes. |
| Strict comparisons | [`two_singles`](../GraphSphericity/Axes/Tests.lean#L36), [`pair_single`](../GraphSphericity/Axes/Tests.lean#L44) and [`two_pairs`](../GraphSphericity/Axes/Tests.lean#L53) yield [`single_good`](../GraphSphericity/Axes/Leading.lean#L23), [`mixed_good`](../GraphSphericity/Axes/Leading.lean#L37), [`within_good`](../GraphSphericity/Axes/Leading.lean#L46) and [`across_good`](../GraphSphericity/Axes/Leading.lean#L65). |
| Distinct sites | [`compare`](../GraphSphericity/Axes/Sites.lean#L46) rescales the threshold. [`realize`](../GraphSphericity/Axes/Realize.lean#L17), [`separate`](../GraphSphericity/Core/Strict.lean#L58) and [`shared`](../GraphSphericity/Core/Upper.lean#L20) give the lemma with injectivity. |
| Residue | [`small`](../GraphSphericity/Residue/Small.lean#L11), [`large_class`](../GraphSphericity/Residue/Color.lean#L35) and [`pack`](../GraphSphericity/Residue/Packing.lean#L10) supply [`radial`](../GraphSphericity/Residue/Radial.lean#L25). |
| Returning a triangle | [`choose_pair`](../GraphSphericity/Selection/Count.lean#L39) counts the three choices. [`Plan.extend`](../GraphSphericity/Selection/Extend.lean#L36) preserves every earlier constraint in [`Plan`](../GraphSphericity/Selection/Plan.lean#L16). |
| Final count | [`select`](../GraphSphericity/Selection/Greedy.lean#L47) and [`Plan.labels`](../GraphSphericity/Selection/Plan.lean#L53) give [`saving`](../GraphSphericity/Core/Upper.lean#L39) whenever $2m\le N$ and $4m\le N+5$. [`three`](../GraphSphericity/Core/Three.lean#L27) handles $N=3$. |

## Section 3. The lower bound

| Claim | Statement | Proof |
|---|---|---|
| Lemma 3.1, arbitrary families | Real Hilbert space and nonpositive off-diagonal products | [`move_hilbert`](../GraphSphericity/Time/Move.lean#L52) |
| Lemma 3.1, finite strict case | [`Lemma_3_1`](../PaperStatements.lean#L50) | [`lemma_3_1`](../GraphSphericity.lean#L55) |
| Lemma 3.2, either ordering of the parts | [`Projection`](../EndStatement.lean#L54) and [`Lemma_3_2`](../PaperStatements.lean#L58) | [`lemma_3_2`](../GraphSphericity.lean#L59) |
| Dimension of a code with products below $1/q$ | [`CodeDimension`](../PaperStatements.lean#L62) | [`code_dimension`](../GraphSphericity.lean#L62) |
| Balanced biclique lower bound | [`Lower`](../PaperStatements.lean#L38) | [`lower`](../GraphSphericity.lean#L35) |

| Step | Lean argument |
|---|---|
| Signed lifts | [`B_lift`](../GraphSphericity/Lorentz/Form.lean#L67) identifies the distance test. [`lift_off`](../GraphSphericity/Lorentz/Projection.lean#L11) gives all the off-diagonal signs. |
| Timelike witness | [`Off.has_negative`](../GraphSphericity/Lorentz/Dependence.lean#L77) and [`Off.witness`](../GraphSphericity/Lorentz/Dependence.lean#L105) produce two combinations with disjoint supports. [`order`](../GraphSphericity/Lorentz/Orientation.lean#L68) orders the parts. |
| Positive block | [`positive`](../GraphSphericity/Lorentz/Positive.lean#L36), [`solve_nn`](../GraphSphericity/Lorentz/Positive.lean#L74) and [`solve_ge`](../GraphSphericity/Lorentz/Positive.lean#L89) justify removal of the block. [`remove_dot`](../GraphSphericity/Lorentz/Removal.lean#L27) and [`Z_u`](../GraphSphericity/Lorentz/Removal.lean#L56) give the remaining products. |
| Spatial dimension | [`axis_square`](../GraphSphericity/Lorentz/Axis.lean#L41) and [`lower`](../GraphSphericity/Lorentz/Axis.lean#L58) control the original axis. [`spatial`](../GraphSphericity/Core/Space.lean#L13) and [`gram_realization`](../GraphSphericity/Core/Realize.lean#L15) preserve the Gram matrix in the required dimension. |
| Moving the axis | [`move_hilbert`](../GraphSphericity/Time/Move.lean#L52) works with arbitrary families of constraints. [`spatial_inner`](../GraphSphericity/Time/Normalized.lean#L22) and [`normalized`](../GraphSphericity/Time/Normalized.lean#L58) verify the change of coordinates and normalization. |
| Both part sizes | [`normalized`](../GraphSphericity/Lorentz/Spatial.lean#L36) and [`projection`](../GraphSphericity/Lorentz/Projection.lean#L32) complete Lemma 3.2. [`projection_dimension`](../GraphSphericity/Core/Dimension.lean#L27), [`lower`](../GraphSphericity/Core/Lower.lean#L17) and [`formula`](../GraphSphericity/Core/Lower.lean#L11) finish the graph bound. |

## Section 4. Odd spherical codes

| Claim | Statement | Proof |
|---|---|---|
| Both principal blocks of one cut | [`WeightedCut`](../PaperStatements.lean#L100) | [`weighted_cut`](../GraphSphericity.lean#L66) |
| Lemma 4.1, reciprocal loss bound | [`Lemma_4_1`](../PaperStatements.lean#L109) | [`lemma_4_1`](../GraphSphericity.lean#L70) |

The signed upper bound is [`Code`](../EndStatement.lean#L46). The parameters
[`ceiling`](../GraphSphericity/Odd/Defs.lean#L11) and [`param`](../GraphSphericity/Odd/Defs.lean#L12) give $s=1/(2d+1)$ and $p=1/(2d)$.
The loss lemma is stated for every matching and every symmetric matrix
satisfying the entry and trace bounds. Its proof is independent of the
existence of a code at the forbidden ceiling.

| Step | Lean argument |
|---|---|
| Cut | [`solve`](../GraphSphericity/Midpoint/Scaling.lean#L16), [`halve`](../GraphSphericity/Midpoint/Partition.lean#L50) and [`scaled`](../GraphSphericity/Midpoint/Scaling.lean#L62) yield [`two_sided_cut`](../GraphSphericity/Midpoint/Cut.lean#L59). [`cut`](../GraphSphericity/Midpoint/Cut.lean#L94) selects a block of the required size. |
| Shift and spectrum | [`shift`](../GraphSphericity/Odd/Defs.lean#L29), [`shift_eq`](../GraphSphericity/Spectral/Shift.lean#L56), [`trace_pow`](../GraphSphericity/Spectral/Basis.lean#L57), [`counts`](../GraphSphericity/Spectral/Top.lean#L41), [`top_lower`](../GraphSphericity/Spectral/Top.lean#L70) and [`moments`](../GraphSphericity/Spectral/Moments.lean#L59) give the trace and rank data. |
| Two tangents | [`Moments.dimension`](../GraphSphericity/Spectral/Cubic.lean#L58) and [`Moments.seven_quarters`](../GraphSphericity/Spectral/Cubic.lean#L88) give $d\ge6$ and $u_j<7/4$. [`quartic_tangent`](../GraphSphericity/Spectral/Quartic.lean#L37) and [`estimate`](../GraphSphericity/Spectral/Estimate.lean#L11) give the quartic trace bound. |
| Rows | [`collision`](../GraphSphericity/Loss/Rows.lean#L23), [`row_cost`](../GraphSphericity/Loss/Rows.lean#L93), [`row_quadratics`](../GraphSphericity/Loss/Scalar.lean#L37) and [`row_both`](../GraphSphericity/Loss/Rows.lean#L106) give both row estimates. |
| Matching | [`threshold`](../GraphSphericity/Loss/Scalar.lean#L24) and [`extract`](../GraphSphericity/Midpoint/Extract.lean#L67) justify [`Matching`](../GraphSphericity/Midpoint/Matching.lean#L9) and its [`loss`](../GraphSphericity/Midpoint/Matching.lean#L22). |
| Cost | [`baseline`](../GraphSphericity/Loss/Endpoints.lean#L9), [`unmatched`](../GraphSphericity/Loss/Endpoints.lean#L24) and [`paired`](../GraphSphericity/Loss/Pair.lean#L50) yield [`trace_lower`](../GraphSphericity/Loss/Budget.lean#L12) and [`budget`](../GraphSphericity/Loss/Budget.lean#L39). |
| Projected dependence | [`select`](../GraphSphericity/Midpoint/Selection.lean#L18), [`dependence`](../GraphSphericity/Midpoint/Selection.lean#L41) and [`orient`](../GraphSphericity/Midpoint/Orientation.lean#L48) choose the columns and orient the pairs. |
| Midpoint | [`average_bound`](../GraphSphericity/Midpoint/Pairs.lean#L58), [`diff_bound`](../GraphSphericity/Midpoint/Absolute.lean#L59) and [`scaled`](../GraphSphericity/Midpoint/Square.lean#L35) lead to [`midpoint`](../GraphSphericity/Midpoint/Theorems.lean#L60). |
| Six discriminants | [`expansion`](../GraphSphericity/Loss/Table.lean#L17), [`table`](../GraphSphericity/Loss/Table.lean#L27) and [`R_pos`](../GraphSphericity/Loss/Table.lean#L46) prove strict positivity. [`R_nonpos`](../GraphSphericity/Loss/Final.lean#L28) and [`contradiction`](../GraphSphericity/Loss/Final.lean#L58) give the opposite inequality and the contradiction. |
| Conclusion | [`obstruction`](../GraphSphericity/Loss/Theorems.lean#L14) and [`odd`](../GraphSphericity/Loss/Theorems.lean#L32) imply [`odd_bound`](../GraphSphericity/Core/Maximum.lean#L71). Restriction to $2d+1$ labels gives [`code_dimension`](../GraphSphericity/Core/Dimension.lean#L11). |

## Section 5. Formal verification

See the [verification guide](VERIFYING.md) for compilation, kernel replay,
the independent statement checks and the optional scalar tests.
