import SphericalCodes.Sharpness.Refinement
import SphericalCodes.Reciprocal.Construction
import SphericalCodes.Discrepancy.Sample

/-! # The exact blocks and attained ceiling for a reciprocal sample -/

noncomputable section
namespace SC.Sharpness
open Constructions Reciprocal Limit
open Kernel hiding H Admissible
open scoped RealInnerProductSpace

variable {m d : ℕ} {t : ℝ}

def centerOp (V : Mat m) : Op := (1/2:ℝ) • lift (H V)
def mixedOp (V : Mat m) : Op := (-(1/2):ℝ) • lift V
def defectOp (V : Mat m) : Op := lift (avg (Fin m)) - centerOp V

theorem realize (hm : m = d+1) (hd : 16 ≤ d) (ht : 0 ≤ t) (hu : t ≤ 1)
    {V : Mat m} (hv : Admissible V (2*t/m)) :
    let r := (m:ℝ) / (d + 2*t)
    ∃ Z : Sample 2, Z.d = d ∧ Z.s = 1 / (d + 2*t) ∧
      Z.D = (1-r) • P m + r • defectOp V ∧ Z.A = r • mixedOp V ∧
      Z.K = r • centerOp V ∧ ∃ i j, i ≠ j ∧ ⟪Z.x i,Z.x j⟫ = Z.s := by
  let r := (m:ℝ) / (d + 2*t)
  have hmp : 0 < m := by omega
  have hd' : (16:ℝ) ≤ d := by exact_mod_cast hd
  have hdp : (0:ℝ) < d := by linarith
  have he : (Fintype.card (Fin m) : ℝ) - 1 + (Fintype.card (Fin m) : ℝ)*(2*t/m) =
      d + 2*t := by
    rw [Fintype.card_fin,mul_div_cancel₀ _ (by positivity),hm,Nat.cast_add,Nat.cast_one]
    ring
  have hξ : ξ (Fintype.card (Fin m)) (2*t/m) = r := by rw [ξ,he,Fintype.card_fin]
  have hσ : ceiling (Fintype.card (Fin m)) (2*t/m) = 1 / (d + 2*t) := by rw [ceiling,he]
  obtain ⟨_,X,Y,⟨hx,hy,hxy⟩,hc,hat⟩ := construction hv (by simp; omega)
    (d := d) (by simpa)
  rw [hσ] at hc
  simp only [hξ,hσ] at hx hy hxy hat
  have hyx (i j : Fin m) : ⟪Y i,X j⟫ = -(r * proj (Fin m) i j) := by
    rw [real_inner_comm,hxy,proj_symm.apply i j]
  have hclose (i : Fin m) : 1 + ⟪X i,Y i⟫ ≤ (Real.sqrt d)⁻¹ := by
    rw [hxy,proj,Matrix.sub_apply,Matrix.one_apply,if_pos rfl,avg_apply,Fintype.card_fin]
    have hsq : 2 * Real.sqrt d ≤ d := by nlinarith [Real.sq_sqrt hdp.le]
    change 1 + -((m:ℝ) / (d+2*t) * (1 - (m:ℝ)⁻¹)) ≤ _
    rw [hm,Nat.cast_add,Nat.cast_one]
    field_simp
    linarith [mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg d)]
  let C := (1/2:ℝ) • H V
  let B := (-(1/2):ℝ) • V
  let D := avg (Fin m) - C
  obtain ⟨Z,hzd,hzs,_,_,hzD,hzA,hzK,hatt⟩ := Discrepancy.sample hm hd (by positivity)
    (by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith) hc hclose hat
    ((1-r) • 1 + r • D) (r • B) (r • C)
    (by
      intro i j
      rw [hx,hy,hxy,hyx]
      simp only [D,C,plus,minus,proj,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,
        Matrix.sub_apply,Matrix.one_apply]
      ring)
    (by
      intro i j
      rw [hx,hy,hxy,hyx]
      simp only [B,plus,minus,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply, Matrix.sub_apply]
      ring)
    (by
      intro i j
      rw [hx,hy,hxy,hyx]
      simp only [C,plus,minus,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply, Matrix.sub_apply]
      ring)
  refine ⟨Z,hzd,hzs,?_,?_,?_,hatt⟩
  · rw [hzD,lift_add,lift_smul,lift_one,lift_smul]
    simp only [D,C,defectOp,centerOp,lift_sub,lift_smul,r]
  · rw [hzA,lift_smul]
    simp only [B,mixedOp,lift_smul,r]
  · rw [hzK,lift_smul]
    simp only [C,centerOp,lift_smul,r]

end SC.Sharpness
