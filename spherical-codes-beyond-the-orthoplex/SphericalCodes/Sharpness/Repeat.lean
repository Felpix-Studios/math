import SphericalCodes.Constructions.Repeat
import SphericalCodes.Reciprocal.Blocks
import SphericalCodes.Kernel.Defs

/-! # Subdividing every cell of a reciprocal construction -/

noncomputable section
namespace SC.Sharpness
open Constructions Reciprocal Matrix
open Kernel (Mat)

variable {k n : ℕ} {V : Mat k} {a : ℝ}

def expand (n : ℕ) (V : Mat k) : Mat (k*n) :=
  (repeated n V).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

lemma expand_apply (n : ℕ) (V : Mat k) (i j : Fin (k*n)) :
    expand n V i j = V (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 / n := rfl

lemma expand_mul (hn : 0 < n) (A B : Mat k) :
    expand n A * expand n B = expand n (A * B) := by
  rw [expand,expand,expand,submatrix_mul_equiv,repeated_mul hn]

lemma expand_add (n : ℕ) (A B : Mat k) :
    expand n (A + B) = expand n A + expand n B := by
  ext i j
  simp only [expand_apply, Matrix.add_apply, add_div]

lemma expand_avg (k n : ℕ) :
    expand n (avg (Fin k)) = avg (Fin (k*n)) := by
  ext i j
  simp [expand_apply,avg_apply,div_eq_mul_inv,mul_comm]

lemma expand_H (hn : 0 < n) (hv : V.IsSymm) : H (expand n V) = expand n (H V) := by
  apply H_unique
  · let f := fun i : Fin (k*n) => (finProdFinEquiv.symm i).1
    have he : expand n (H V) = (n:ℝ)⁻¹ • (H V).submatrix f f := by
      ext i j
      rw [expand_apply,Matrix.smul_apply,smul_eq_mul,submatrix_apply,div_eq_inv_mul]
    rw [he]
    exact PosSemidef.one.add (((H_psd hv).submatrix f).smul (by positivity))
  · rw [expand_mul hn,← expand_add,← expand_add,H_square hv,expand_mul hn]

lemma expand_admissible (hn : 0 < n) (hv : Admissible V a) :
    Admissible (expand n V) (a/n) := by
  refine ⟨(repeated_symm n hv.symm).submatrix _,?_,?_,?_,?_⟩
  · intro i
    rw [expand_apply,hv.diag,zero_div]
  · intro i
    rw [← Equiv.sum_comp finProdFinEquiv (expand n V i)]
    simp only [expand_apply,Equiv.symm_apply_apply,Fintype.sum_prod_type,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div,
      hv.row,zero_div,mul_zero]
  · intro i
    rw [expand_H hn hv.symm,expand_apply,hv.hdiag]
  · intro i j _
    have hc := hv.cap_all (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
    rw [S_apply] at hc
    rw [expand_H hn hv.symm,expand_apply,expand_apply,abs_div, Nat.abs_cast,← add_div,
      Fintype.card_fin,Nat.cast_mul,div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right (by rw [Fintype.card_fin] at hc; linarith only [hc])
      (Nat.cast_nonneg _)

end SC.Sharpness
