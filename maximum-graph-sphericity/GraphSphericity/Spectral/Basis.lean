import GraphSphericity.Spectral.Shift

/-! # Quadratic forms and trace identities in an orthonormal eigenbasis -/

noncomputable section
namespace GS.Spectral
open GS.Odd Matrix Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}

def basisMat (hP : P.IsHermitian) : Matrix ι ι ℝ := hP.eigenvectorUnitary

lemma basis_left (hP : P.IsHermitian) : (basisMat hP)ᵀ * basisMat hP = 1 :=
  Unitary.coe_star_mul_self hP.eigenvectorUnitary

lemma basis_right (hP : P.IsHermitian) : basisMat hP * (basisMat hP)ᵀ = 1 :=
  Unitary.coe_mul_star_self hP.eigenvectorUnitary

lemma basis_diag (hP : P.IsHermitian) :
    (basisMat hP)ᵀ * P * basisMat hP = diagonal hP.eigenvalues := by
  have h := hP.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at h
  exact h

lemma diag_basis (hP : P.IsHermitian) :
    P = basisMat hP * diagonal hP.eigenvalues * (basisMat hP)ᵀ := by
  have h := hP.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

lemma rayleigh_le (hP : P.IsHermitian) {t : ℝ} (hb : ∀ i, hP.eigenvalues i ≤ t)
    (x : ι → ℝ) : x ⬝ᵥ (P *ᵥ x) ≤ t * (x ⬝ᵥ x) := by
  let y := x ᵥ* basisMat hP
  have hy : y ⬝ᵥ y = x ⬝ᵥ x := by
    unfold y
    rw [← dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,basis_right,one_mulVec]
  rw [← hy,diag_basis hP,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,mulVec_transpose]
  change y ⬝ᵥ (diagonal hP.eigenvalues *ᵥ y) ≤ t * (y ⬝ᵥ y)
  simp only [dotProduct,mulVec_diagonal,mul_sum]
  exact sum_le_sum fun i _ => by
    rw [mul_left_comm (y i)]
    exact mul_le_mul_of_nonneg_right (hb i) (mul_self_nonneg _)

lemma eigenvalue_le (hP : P.IsHermitian) {t : ℝ}
    (h : ∀ x, x ⬝ᵥ (P *ᵥ x) ≤ t * (x ⬝ᵥ x)) (i : ι) : hP.eigenvalues i ≤ t := by
  let x := fun j => basisMat hP j i
  have hd : x ⬝ᵥ x = 1 := by
    simpa [x,dotProduct,mul_apply] using congrArg (fun M : Matrix ι ι ℝ => M i i) (basis_left hP)
  have he : hP.eigenvalues i = x ⬝ᵥ (P *ᵥ x) := by
    have hh := basis_diag hP
    rw [Matrix.mul_assoc] at hh
    simpa [x,mul_apply,mulVec,dotProduct] using
      (congrArg (fun M : Matrix ι ι ℝ => M i i) hh).symm
  rw [he]
  exact (h _).trans_eq (by rw [hd,mul_one])

theorem trace_pow (hP : P.IsHermitian) (k : ℕ) :
    (P^k).trace = ∑ i, hP.eigenvalues i ^ k := by
  have h := congrArg (fun M => M ^ k) hP.spectral_theorem
  rw [← map_pow,diagonal_pow,Unitary.conjStarAlgAut_apply] at h
  change P^k = basisMat hP * diagonal (fun i => hP.eigenvalues i ^ k) * (basisMat hP)ᵀ at h
  rw [h,trace_mul_cycle,basis_left,one_mul,trace_diagonal]

theorem trace_quartic (hP : P.IsHermitian) (p : ℝ) :
    quartic p P = ∑ i, F p (hP.eigenvalues i) := by
  have he : (P*P-1)*(P*P-1) = P^4-P^2-P^2+1 := by noncomm_ring
  rw [quartic,he,← sq P]
  simp only [trace_sub,trace_add,trace_smul,smul_eq_mul,trace_pow hP,trace_one,
    F,sum_sub_distrib,← mul_sum]
  have h : ∀ t : ℝ, (t^2-1)^2 = t^4-t^2-t^2+1 := by intro t; ring
  simp only [h,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]

end GS.Spectral
