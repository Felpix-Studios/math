import SphericalCodes.Constructions.Pair

/-!
# A support graph determines both matrices

On the zero-sum subspace, the centered factors X and Y are positive
inverses. For a second solution put T = X - X'. Then Y' T Y = Y' - Y.
Complementarity makes tr(T (Y' - Y)) zero. This trace is the squared
Frobenius norm of a product of T and two Gram factors.
-/

noncomputable section
namespace SC.Constructions
open EndStatement Matrix
open scoped MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {C D C' D' : Matrix ι ι ℝ}

lemma side_psd_left (p : StochasticPair C D) : (side C).PosSemidef :=
  side_posSemidef p.hCsym p.hCrow p.hpos

lemma side_psd_right (p : StochasticPair C D) : (side D).PosSemidef := by
  have h := (side_psd_left p).conjTranspose_mul_mul_same (side D)
  rwa [conjTranspose_eq_transpose_of_trivial, (side_symm p.hDsym).eq, mul_assoc,
    side_mul p.hCrow p.hDrow p.hDsym p.hCD, mul_proj_of_centered (side_row p.hDrow)] at h

lemma pair_disjoint (p : StochasticPair C D) (i j : ι) : C i j * D i j = 0 := by
  have h : (C * D) i i + (C * D) i i = C i i + D i i :=
    congrArg (fun M : Matrix ι ι ℝ ↦ M i i) p.hCD
  rw [p.hCdiag, p.hDdiag] at h
  have hz : ∑ k, C i k * D k i = 0 := by
    rw [← Matrix.mul_apply]
    linarith
  rw [← p.hDsym.apply i j]
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦
    mul_nonneg (p.hCnonneg i k) (p.hDnonneg k i))).mp hz j (Finset.mem_univ j)

private lemma trace_vanish {Y Y' T : Matrix ι ι ℝ}
    (hY : Y.PosSemidef) (hY' : Y'.PosSemidef) (hT : T.IsSymm)
    (h : (T * (Y' * T * Y)).trace = 0) : Y' * T * Y = 0 := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hY.nonneg
  obtain ⟨F, hF⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hY'.nonneg
  rw [star_eq_conjTranspose] at hB hF
  have hz : F * T * Bᴴ = 0 := by
    apply trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_mul,
      (isHermitian_iff_isSymm.mpr hT).eq, mul_assoc B, trace_mul_comm B]
    rw [hB, hF] at h
    simpa only [mul_assoc] using h
  rw [hB, hF]
  calc
    _ = Fᴴ * (F * T * Bᴴ) * B := by simp only [mul_assoc]
    _ = 0 := by rw [hz, mul_zero, zero_mul]

private lemma side_injective (h : side C = side D) : C = D := by
  ext i j
  have he := congrArg (fun M : Matrix ι ι ℝ ↦ M i j) h
  simp only [side, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at he
  linarith

/-- All solutions compatible with a fixed two-coloring coincide, even when
some edges carry zero weight in both colors. -/
theorem compatible_unique (p : StochasticPair C D) (p' : StochasticPair C' D')
    (h : ∀ i j, C i j * D' i j = 0) (h' : ∀ i j, C' i j * D i j = 0) :
    C = C' ∧ D = D' := by
  let T := side C - side C'
  have ht : T.IsSymm := (side_symm p.hCsym).sub (side_symm p'.hCsym)
  have hXY := side_mul p.hCrow p.hDrow p.hDsym p.hCD
  have hYX' := side_mul p'.hDrow p'.hCrow p'.hCsym (p'.hDC.trans (add_comm _ _))
  have he : side D' * T * side D = side D' - side D := by
    rw [show T = _ from rfl, mul_sub, sub_mul, hYX', mul_assoc, hXY,
      mul_proj_of_centered (side_row p'.hDrow),
      proj_mul_of_centered (side_symm p.hDsym) (side_row p.hDrow)]
  have hz : (T * (side D' * T * side D)).trace = 0 := by
    rw [he, Matrix.trace]
    apply Finset.sum_eq_zero
    intro i _
    rw [Matrix.diag_apply, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro j _
    rw [((side_symm p'.hDsym).sub (side_symm p.hDsym)).apply i j]
    simp only [T, side, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination 4 * h i j - 4 * pair_disjoint p i j - 4 * pair_disjoint p' i j + 4 * h' i j
  have hzero := trace_vanish (side_psd_right p) (side_psd_right p') ht hz
  rw [he, sub_eq_zero] at hzero
  have hc : side C = side C' := by
    calc
      _ = side C * proj ι := (mul_proj_of_centered (side_row p.hCrow)).symm
      _ = side C * (side D' * side C') := by rw [hYX']
      _ = _ := by rw [hzero, ← mul_assoc, hXY,
          proj_mul_of_centered (side_symm p'.hCsym) (side_row p'.hCrow)]
  exact ⟨side_injective hc, side_injective hzero.symm⟩

/-- Theorem 3.1, support uniqueness. -/
theorem support_unique (p : StochasticPair C D) (p' : StochasticPair C' D')
    (h : ∀ i j, C i j = 0 ↔ C' i j = 0) : C = C' ∧ D = D' := by
  apply compatible_unique p p'
  · intro i j
    simpa only [mul_eq_zero, h i j] using pair_disjoint p' i j
  · intro i j
    simpa only [mul_eq_zero, h i j] using pair_disjoint p i j

end SC.Constructions
