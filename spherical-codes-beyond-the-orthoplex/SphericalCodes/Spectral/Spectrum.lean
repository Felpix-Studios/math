import SphericalCodes.Spectral.Rows

/-! # Spectrum of the nonnegative shift

In the eigenbasis of the shift, compress to the coordinates with eigenvalue
strictly above one. There the rank-one term is positive definite, so at most
one such coordinate exists. The same argument below one bounds their number
by the rank of the Gram matrix.
-/

noncomputable section
namespace SC.Spectral
open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Q G : Matrix ι ι ℝ} {s : ℝ}

/-- The orthogonal matrix with columns a real eigenbasis. -/
def basisMat (hQ : Q.IsHermitian) : Matrix ι ι ℝ := hQ.eigenvectorUnitary

theorem basis_left (hQ : Q.IsHermitian) : (basisMat hQ)ᵀ * basisMat hQ = 1 := by
  exact Unitary.coe_star_mul_self hQ.eigenvectorUnitary

theorem basis_right (hQ : Q.IsHermitian) : basisMat hQ * (basisMat hQ)ᵀ = 1 := by
  exact Unitary.coe_mul_star_self hQ.eigenvectorUnitary

theorem basis_diag (hQ : Q.IsHermitian) :
    (basisMat hQ)ᵀ * Q * basisMat hQ = diagonal hQ.eigenvalues := by
  have h := hQ.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at h
  exact h

theorem diag_basis (hQ : Q.IsHermitian) :
    Q = basisMat hQ * diagonal hQ.eigenvalues * (basisMat hQ)ᵀ := by
  have h := hQ.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

theorem diag_basis_pow (hQ : Q.IsHermitian) (k : ℕ) :
    Q ^ k = basisMat hQ * diagonal (fun i => hQ.eigenvalues i ^ k) * (basisMat hQ)ᵀ := by
  have h := congrArg (fun A => A ^ k) hQ.spectral_theorem
  rw [← map_pow, diagonal_pow, Unitary.conjStarAlgAut_apply] at h
  exact h

theorem trace_pow (hQ : Q.IsHermitian) (k : ℕ) :
    (Q ^ k).trace = ∑ i, hQ.eigenvalues i ^ k := by
  rw [diag_basis_pow hQ, trace_mul_cycle, basis_left, one_mul, trace_diagonal]

theorem trace_eig (hQ : Q.IsHermitian) : Q.trace = ∑ i, hQ.eigenvalues i := by
  simpa using trace_pow hQ 1

theorem trace_sq (hQ : Q.IsHermitian) : (Q * Q).trace = ∑ i, hQ.eigenvalues i ^ 2 := by
  simpa only [sq] using trace_pow hQ 2

theorem frobSq_sq (hQ : Q.IsHermitian) : frobSq (Q * Q) = ∑ i, hQ.eigenvalues i ^ 4 := by
  rw [← trace_mul_self (sq_hermitian hQ), ← trace_pow hQ]
  congr 1
  noncomm_ring

theorem frobSq_sq_sub_one (hQ : Q.IsHermitian) :
    frobSq (Q * Q - 1) = ∑ i, (hQ.eigenvalues i ^ 2 - 1) ^ 2 := by
  rw [frobSq_sub_one, frobSq_sq hQ, trace_sq hQ, mul_sum,
    ← show (∑ _ : ι, (1 : ℝ)) = Fintype.card ι by simp,
    ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem basis_col_norm (hQ : Q.IsHermitian) (i : ι) :
    ∑ j, basisMat hQ j i ^ 2 = 1 := by
  simpa [mul_apply, sq] using congrArg (fun A : Matrix ι ι ℝ => A i i) (basis_left hQ)

theorem basis_row_norm (hQ : Q.IsHermitian) (i : ι) :
    ∑ j, basisMat hQ i j ^ 2 = 1 := by
  simpa [mul_apply, sq] using congrArg (fun A : Matrix ι ι ℝ => A i i) (basis_right hQ)

theorem ev_abs_bound (hQ : Q.IsHermitian) (C : ℝ)
    (h : ∀ x, |x ⬝ᵥ (Q *ᵥ x)| ≤ C * (x ⬝ᵥ x)) (i : ι) :
    |hQ.eigenvalues i| ≤ C := by
  have hd : (fun j => basisMat hQ j i) ⬝ᵥ (fun j => basisMat hQ j i) = 1 := by
    simpa only [dotProduct, sq] using basis_col_norm hQ i
  have he : hQ.eigenvalues i =
      (fun j => basisMat hQ j i) ⬝ᵥ (Q *ᵥ fun j => basisMat hQ j i) := by
    have hdg := basis_diag hQ
    rw [Matrix.mul_assoc] at hdg
    have hh := congrArg (fun A : Matrix ι ι ℝ => A i i) hdg
    simpa [mul_apply, mulVec, dotProduct] using hh.symm
  rw [he]
  exact (h _).trans_eq (by rw [hd, mul_one])

theorem shift_abs_bound (hs : 0 < s) (hs' : s < 1) (hpos : G.PosSemidef)
    (hdiag : ∀ i, G i i = 1) (hceil : ∀ i j, i ≠ j → G i j ≤ s) (i : ι) :
    |(shift_h s G hpos).eigenvalues i| ≤ 1 + Fintype.card ι * (s / (1 - s)) :=
  ev_abs_bound _ _ (abs_shift_dot_le hs hs' hpos hdiag hceil) i

private theorem count_rank {A B U : Matrix ι ι ℝ} (hB : B.PosSemidef)
    {x y : ι → ℝ} (h : Uᵀ * (A - B) * U = diagonal x - diagonal y) :
    #{i | y i < x i} ≤ A.rank := by
  let e : {i // y i < x i} → ι := Subtype.val
  have ha : Uᵀ * A * U = diagonal (fun i => x i - y i) + Uᵀ * B * U := by
    rw [mul_sub, sub_mul, diagonal_sub] at h
    exact sub_eq_iff_eq_add.mp h
  have hp : ((Uᵀ * A * U).submatrix e e).PosDef := by
    rw [ha, submatrix_add, Pi.add_apply, Pi.add_apply, submatrix_diagonal _ e Subtype.val_injective]
    have hb : (Uᵀ * B * U).PosSemidef := hB.conjTranspose_mul_mul_same U
    exact (PosDef.diagonal (fun i => sub_pos.mpr i.property)).add_posSemidef (hb.submatrix e)
  rw [← Fintype.card_subtype (fun i => y i < x i), ← rank_of_isUnit _ hp.isUnit]
  exact (rank_submatrix_le _ _ _).trans ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))

private theorem shift_decompose (s : ℝ) (G : Matrix ι ι ℝ) (hpos : G.PosSemidef) :
    (basisMat (shift_h s G hpos))ᵀ *
      ((s / (1 - s)) • Matrix.of (fun _ _ => 1) - (1 - s)⁻¹ • G) *
        basisMat (shift_h s G hpos) =
      diagonal (shift_h s G hpos).eigenvalues - diagonal (fun _ => 1) := by
  rw [← basis_diag (shift_h s G hpos), diagonal_one,
    show (s / (1 - s)) • Matrix.of (fun _ _ => 1) - (1 - s)⁻¹ • G = shift s G - 1 from
      by unfold shift; abel, mul_sub, sub_mul, mul_one, basis_left]

theorem shift_num_above (hs' : s < 1) (hpos : G.PosSemidef) :
    #{i | 1 < (shift_h s G hpos).eigenvalues i} ≤ 1 := by
  have h := count_rank (hpos.smul (inv_nonneg.mpr (sub_nonneg.mpr hs'.le)))
    (shift_decompose s G hpos)
  refine h.trans ?_
  rw [show (s / (1 - s)) • (Matrix.of (fun _ _ : ι => (1 : ℝ))) =
    vecMulVec (fun _ => s / (1 - s)) (fun _ => 1) by ext i j; simp [vecMulVec]]
  exact rank_vecMulVec_le _ _

theorem shift_num_below (hs : 0 < s) (hs' : s < 1) (hpos : G.PosSemidef) :
    #{i | (shift_h s G hpos).eigenvalues i < 1} ≤ G.rank := by
  have hj : (Matrix.of (fun _ _ : ι => (1 : ℝ))).PosSemidef := by
    convert posSemidef_vecMulVec_self_star (fun _ : ι => (1 : ℝ)) using 1
    ext i j
    simp [vecMulVec]
  have h := congrArg Neg.neg (shift_decompose s G hpos)
  rw [← Matrix.neg_mul, ← Matrix.mul_neg, neg_sub, neg_sub] at h
  have ht := sub_pos.mpr hs'
  have ha := count_rank (hj.smul (div_pos hs ht).le) h
  rwa [rank_smul_of_mem_nonZeroDivisors G
    (mem_nonZeroDivisors_of_ne_zero (inv_pos.mpr ht).ne')] at ha

end SC.Spectral
