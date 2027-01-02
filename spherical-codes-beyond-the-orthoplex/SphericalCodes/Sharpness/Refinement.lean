import SphericalCodes.Sharpness.Repeat
import SphericalCodes.Kernel.Lift

/-! # Equal subdivision leaves a step operator unchanged -/

noncomputable section
namespace SC.Sharpness
open Kernel
open scoped RealInnerProductSpace

variable {k n : ℕ}

private theorem inner_part (i : Fin k) (j : Fin n) :
    ⟪e k i,e (k*n) (finProdFinEquiv (i,j))⟫ = (Real.sqrt n)⁻¹ := by
  let t := finProdFinEquiv (i,j)
  have hk : (0:ℝ) < k := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  have hv : (t:ℝ) = j + (n:ℝ) * i := by exact_mod_cast finProdFinEquiv_apply_val (i,j)
  have hl : (i:ℝ) / k ≤ t / (↑(k*n:ℕ):ℝ) := by
    rw [hv,Nat.cast_mul]
    field_simp
    linarith [(Nat.cast_nonneg (α := ℝ) j.val)]
  have hr : ((t:ℝ)+1) / (↑(k*n:ℕ):ℝ) ≤ ((i:ℝ)+1) / k := by
    rw [hv,Nat.cast_mul]
    field_simp
    linarith [show (j:ℝ) + 1 ≤ n by exact_mod_cast j.isLt]
  change ⟪e k i,e (k*n) t⟫ = _
  rw [e,e,real_inner_smul_left,real_inner_smul_right,
    ind_inner (by positivity) (right_le_one i),min_eq_right hr,max_eq_right hl,← sub_div,
    add_sub_cancel_left,max_eq_left (by positivity),Nat.cast_mul,Real.sqrt_mul hk.le]
  field_simp
  rw [Real.sq_sqrt hk.le,Real.sq_sqrt hn.le]

private theorem split_cell (hn : 0 < n) (i : Fin k) :
    e k i = ∑ j : Fin n, (Real.sqrt n)⁻¹ • e (k*n) (finProdFinEquiv (i,j)) := by
  let v (j : Fin n) := e (k*n) (finProdFinEquiv (i,j))
  have ho : Orthonormal ℝ v :=
    (e_orthonormal _).comp (fun j => finProdFinEquiv (i,j))
      (fun _ _ h => (Prod.mk.inj (finProdFinEquiv.injective h)).2)
  have he : ∑ _ : Fin n, (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ = 1 := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← mul_inv, Real.mul_self_sqrt (by positivity), mul_inv_cancel₀ (by positivity)]
  have hp : ‖∑ j, (Real.sqrt n)⁻¹ • v j‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq,ho.inner_sum]
    simpa only [starRingEnd_apply,star_trivial] using he
  have hu : ⟪e k i,∑ j, (Real.sqrt n)⁻¹ • v j⟫ = 1 := by
    simp only [inner_sum,real_inner_smul_right,v,inner_part]
    exact he
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq_real,(e_orthonormal k).norm_eq_one,hu,hp]
  norm_num

private lemma lift_form (V : Mat k) (x y : H) :
    ⟪x,lift V y⟫ = ∑ i, ∑ j, ⟪e k i,y⟫ * V j i * ⟪x,e k j⟫ := by
  have h : lift V y = lift V (P k y) := by rw [← mul_apply_eq_comp,lift_P]
  rw [h,P_apply_sum,map_sum]
  simp only [map_smul,lift_e,inner_sum,real_inner_smul_right, Finset.mul_sum,mul_assoc]

theorem lift_expand (hn : 0 < n) (V : Mat k) : lift (expand n V) = lift V := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℝ
  intro x
  rw [lift_form,lift_form,← Equiv.sum_comp finProdFinEquiv (fun i : Fin (k*n) =>
    ∑ j, ⟪e (k*n) i,y⟫ * expand n V j i * ⟪x,e (k*n) j⟫),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsum (f : Fin (k*n) → ℝ) : ∑ j, f j =
      ∑ j : Fin k, ∑ b : Fin n, f (finProdFinEquiv (j,b)) := by
    rw [← Equiv.sum_comp finProdFinEquiv f,Fintype.sum_prod_type]
  simp only [hsum,expand_apply,Equiv.symm_apply_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [split_cell hn i]
  conv_rhs => rhs; rw [split_cell hn j]
  simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  ring

end SC.Sharpness
