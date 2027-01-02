import SphericalCodes.Blocks.Schur

/-! # Geometric meaning of the residual block -/

noncomputable section
namespace SC.Blocks
open Matrix EndStatement
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

omit [Fintype ι] [DecidableEq ι] in
def mixed (U W : ι → Space d) := Matrix.of fun i j => ⟪U i,W j⟫

/-- Removing the components of the centers parallel to the differences
gives exactly the residual in the dimension criterion. -/
theorem residual_gram (U W : ι → Space d) :
    let R := Submodule.span ℝ (Set.range W)
    let A := mixed U W
    let Q := pinv (isHermitian_gram ℝ W)
    gram ℝ (fun i => Rᗮ.starProjection (U i)) = gram ℝ U - A*Q*Aᵀ := by
  let R := Submodule.span ℝ (Set.range W)
  let A := mixed U W
  let T := gram ℝ W
  let ht := isHermitian_gram ℝ W
  let B := A*pinv ht
  have hr : Realized d (gram ℝ U) A T := ⟨U,W,rfl,fun _ _ => rfl,rfl⟩
  have hA := kernel_annihilation ht (realized_iff.mp hr).1
  have hB : B*T = A := by
    unfold B T
    rw [Matrix.mul_assoc,pinv_mul ht,mul_sub,hA,Matrix.mul_one,sub_zero]
  have he (i) : R.starProjection (U i) = ∑ k, B i k • W k := by
    apply Submodule.eq_starProjection_of_mem_orthogonal
    · exact R.sum_mem fun k _ => R.smul_mem _ (Submodule.subset_span ⟨k,rfl⟩)
    rw [Submodule.mem_orthogonal']
    intro v hv
    induction hv using Submodule.span_induction with
    | mem u h =>
      obtain ⟨j,rfl⟩ := h
      rw [inner_sub_left,sum_inner]
      simp only [real_inner_smul_left]
      exact sub_eq_zero.mpr (congrArg (fun M : Matrix ι ι ℝ => M i j) hB.symm)
    | zero => exact inner_zero_right _
    | add a b _ _ ha hb => rw [inner_add_right,ha,hb,add_zero]
    | smul a v _ hv => rw [real_inner_smul_right,hv,mul_zero]
  dsimp only
  change gram ℝ (fun i => Rᗮ.starProjection (U i)) = gram ℝ U - B*Aᵀ
  ext i j
  have hz := (R.mem_orthogonal' _).mp (Rᗮ.starProjection_apply_mem (U i)) _
    (R.starProjection_apply_mem (U j))
  rw [gram_apply,Submodule.starProjection_orthogonal_val (K:=R) (U j),
    inner_sub_right,hz,sub_zero,Submodule.starProjection_orthogonal_val,
    he,inner_sub_left,sum_inner,Matrix.sub_apply,gram_apply,mul_apply]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by
    rw [real_inner_smul_left,real_inner_comm,transpose_apply]; rfl

end SC.Blocks
