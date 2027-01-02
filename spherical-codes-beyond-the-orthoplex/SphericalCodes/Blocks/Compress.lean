import SphericalCodes.Blocks.Realization

/-! # Low rank approximation of a positive semidefinite matrix -/

noncomputable section
namespace SC.Blocks
open EndStatement Matrix Spectral Finset

variable {ι : Type} [Fintype ι] {K : Matrix ι ι ℝ}

/-- Truncate a positive semidefinite matrix at eigenvalue τ.
The discarded matrix is positive semidefinite and its squared
Frobenius norm is bounded by τ times the original trace. -/
theorem compress {τ L : ℝ} (hτ : 0 < τ) (hK : K.PosSemidef) (ht : K.trace ≤ L) :
    ∃ v : ι → Space ⌈L/τ⌉₊,
      (K - gram ℝ v).PosSemidef ∧ frobSq (K-gram ℝ v) ≤ τ*L := by
  classical
  let e := hK.isHermitian.eigenvalues
  let U := basisMat hK.isHermitian
  let a := fun i => if τ ≤ e i then e i else 0
  let b := fun i => e i - a i
  let A := U * diagonal a * Uᵀ
  let B := U * diagonal b * Uᵀ
  have he (i) : 0 ≤ e i := hK.eigenvalues_nonneg i
  have hsum : ∑ i, e i ≤ L := (trace_eig hK.isHermitian).symm.trans_le ht
  have ha (i) : 0 ≤ a i := by unfold a; split <;> simp [he]
  have hb (i) : 0 ≤ b i := by unfold b a; split <;> simp [he]
  have hbt (i) : b i ≤ τ := by
    unfold b a
    split
    · simpa using hτ.le
    · simp; order
  have hA : A.PosSemidef := (PosSemidef.diagonal ha).mul_mul_conjTranspose_same U
  have hB : B.PosSemidef := (PosSemidef.diagonal hb).mul_mul_conjTranspose_same U
  have hid : K-A = B := by
    have h1 : K = U * diagonal e * Uᵀ := diag_basis hK.isHermitian
    unfold A B
    conv_lhs => arg 1; rw [h1]
    rw [← sub_mul,← mul_sub,← diagonal_sub]
  have hr : A.rank ≤ ⌈L/τ⌉₊ := by
    refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)
    rw [rank_diagonal,Fintype.card_subtype]
    have h1 : ∑ i, (if a i ≠ 0 then τ else 0) ≤ L := by
      apply le_trans _ hsum
      refine sum_le_sum fun i _ => ?_
      by_cases h : τ ≤ e i
      · split <;> first | exact h | exact he _
      · simp [a,h,he]
    rw [← sum_filter,sum_const,nsmul_eq_mul,← le_div_iff₀ hτ] at h1
    exact_mod_cast h1.trans (Nat.le_ceil _)
  obtain ⟨v,hv⟩ := gram_realization hA hr
  refine ⟨v,?_⟩
  rw [hv,hid]
  refine ⟨hB,?_⟩
  have h1 : B*B = U * diagonal (fun i => b i * b i) * Uᵀ := by
    have hU : Uᵀ * U = 1 := basis_left _
    unfold B
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc, Matrix.mul_assoc _ Uᵀ, hU, Matrix.mul_one,
      Matrix.mul_assoc U, diagonal_mul_diagonal]
  have hU : Uᵀ * U = 1 := basis_left _
  rw [← trace_mul_self hB.isHermitian,h1,trace_mul_cycle,hU,Matrix.one_mul,trace_diagonal]
  apply le_trans _ (mul_le_mul_of_nonneg_left hsum hτ.le)
  rw [Finset.mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul (hbt i) (sub_le_self _ (ha i)) (hb i) hτ.le

end SC.Blocks
