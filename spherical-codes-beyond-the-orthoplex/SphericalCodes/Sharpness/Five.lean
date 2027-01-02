import SphericalCodes.Constructions.Paley
import SphericalCodes.Reciprocal.Radial
import SphericalCodes.Kernel.Defs

/-!
# A five-cycle at every target trace

For the Paley pair of order five, the reciprocal root is half the
projection off the constants. This gives the scale explicitly in terms
of the desired trace.
-/

noncomputable section
namespace SC.Sharpness
open Constructions Reciprocal Matrix
open Kernel (Mat)

private theorem five_pair :
    ∃ V : Mat 5, Admissible V (2 / 5) ∧ H V = (1/2:ℝ) • proj (Fin 5) := by
  obtain ⟨hF⟩ := Fintype.nonempty_field_iff.mpr
    (show IsPrimePow (Fintype.card (Fin 5)) by
      rw [Fintype.card_fin]
      exact (by norm_num : Nat.Prime 5).isPrimePow)
  have hp := paley_pair (F := Fin 5) (by norm_num)
  refine ⟨_,by simpa using (from_pair hp).1,?_⟩
  rw [dictionary hp]
  ext i j
  simp only [paley,proj,Matrix.sub_apply,Matrix.add_apply,Matrix.neg_apply,
    Matrix.smul_apply,smul_eq_mul,ones_apply,avg_apply,Fintype.card_fin]
  push_cast
  ring

theorem five {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    ∃ V : Mat 5, Admissible V (2*t/5) := by
  obtain ⟨W,hW,hp⟩ := five_pair
  let z := Real.sqrt ((t^2 + 4*t)/5)
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hz' : z ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith⟩
  have hz2 : z * z = (t^2 + 4*t)/5 := Real.mul_self_sqrt (by positivity)
  have hsq : H W * H W = (1/2:ℝ) • H W := by
    rw [hp,Matrix.smul_mul,Matrix.mul_smul,mul_proj_of_centered proj_sum]
  have he : H (z • W) = t • H W := by
    apply H_unique
    · exact PosSemidef.one.add ((H_psd hW.symm).smul ht)
    · rw [Matrix.smul_mul, Matrix.mul_smul, hsq, Matrix.smul_mul, Matrix.mul_smul,
        ← H_square hW.symm, hsq, smul_smul z, hz2]
      ext i j
      simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
      ring
  refine ⟨z • W,admissible_scale hW hz hz' ?_⟩
  intro i
  rw [he,Matrix.smul_apply,hW.hdiag,smul_eq_mul]
  ring

end SC.Sharpness
