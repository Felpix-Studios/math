import SphericalCodes.Fixed.Strict

/-! # Three equal cells and the interval for the second paired constant

The construction gives the upper endpoint. Whether it is optimal
remains open.
-/

noncomputable section
namespace SC.Capacity
open SC.Fixed
open scoped RealInnerProductSpace

private theorem inner_three (a b : Bool) :
    ⟪sign a * Real.sqrt (3/2), sign b * Real.sqrt (3/2)⟫ = sign a * sign b * (3/2) := by
  rw [Real.inner_apply]
  linear_combination (sign a * sign b) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/2)

abbrev threeCells : Table 2 (3/2) where
  I := Fin 3
  V := ℝ
  dim := by simp
  p := fun _ => 1/3
  pos := by intros; norm_num
  mass := by norm_num
  x := fun _ b => sign b * Real.sqrt (3/2)
  bound := by
    intro i j a b
    rw [inner_three]
    split <;> cases a <;> cases b <;> norm_num [sign]

theorem threeCells_blocks (i j : Fin 3) :
    threeCells.K i j = 0 ∧ threeCells.A i j = 0 ∧
    threeCells.D i j = if i=j then 3/2 else -(3/2) := by
  have hU (i : Fin 3) : threeCells.U i = 0 := by
    change (2:ℝ)⁻¹ * (sign true * Real.sqrt (3/2) + sign false * Real.sqrt (3/2)) = 0
    norm_num [sign]
  have hW (i : Fin 3) : threeCells.W i = Real.sqrt (3/2) := by
    change (2:ℝ)⁻¹ * (sign true * Real.sqrt (3/2) - sign false * Real.sqrt (3/2)) = _
    norm_num [sign]
    ring
  rw [Table.K,Table.A,Table.D,hU,hW,hW,inner_zero_left,inner_zero_left]
  rw [show threeCells.p i = 1/3 from rfl,Real.inner_apply,Real.mul_self_sqrt (by norm_num)]
  by_cases hij : i = j <;> norm_num [hij]

open Matrix Polynomial in
/-- The three nonzero eigenvalues, including multiplicity, of the
matrix of the operator on the normalized cell indicators. -/
theorem threeCells_spectrum :
    (Matrix.of (fun i j : Fin 3 => threeCells.D i j / 3)).charpoly.roots =
      ({1,1,-(1/2)} : Multiset ℝ) := by
  let B := Matrix.of (fun i j : Fin 3 => threeCells.D i j / 3)
  have hp : B.charpoly = (X - C (1:ℝ))^2 * (X - C (-(1/2:ℝ))) := by
    apply Polynomial.funext
    intro x
    rw [charpoly,det_fin_three]
    have h02 : (0:Fin 3) ≠ 2 := by decide
    have h12 : (1:Fin 3) ≠ 2 := by decide
    norm_num [charmatrix_apply,diagonal_apply,B,(fun i j => (threeCells_blocks i j).2.2),
      h02,h02.symm,h12,h12.symm]
    ring
  have hz : (X - C (1:ℝ))^2 * (X - C (-(1/2:ℝ))) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _)
  rw [hp, roots_mul hz, roots_pow, roots_X_sub_C, roots_X_sub_C, two_smul]
  rfl

theorem kappa_two : Real.sqrt 2 < kappa 2 ∧ kappa 2 ≤ 3/2 := by
  refine ⟨?_,kappa_le (by norm_num) ⟨threeCells⟩⟩
  simpa using kappa_strict (by decide : 2 ≤ 2)

end SC.Capacity
