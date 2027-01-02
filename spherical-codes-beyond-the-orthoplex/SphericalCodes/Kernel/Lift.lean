import SphericalCodes.Kernel.Embed

/-! # Matrix operations on equal step kernels -/

noncomputable section
namespace SC.Kernel
open Module ContinuousLinearMap
open scoped RealInnerProductSpace Matrix

variable {m : ℕ}

lemma lift_apply (B : Mat m) (x : H) :
    lift B x = embed m (B.toEuclideanLin ((embed m).adjoint x)) := rfl

lemma lift_zero (m : ℕ) : lift (0 : Mat m) = 0 := by
  ext x
  simp [lift_apply]

lemma lift_one (m : ℕ) : lift (1 : Mat m) = P m := by
  unfold lift
  rw [map_one]
  rfl

lemma lift_add (B C : Mat m) : lift (B+C) = lift B + lift C := by
  apply ContinuousLinearMap.ext
  intro x
  simp [lift_apply]

lemma lift_sub (B C : Mat m) : lift (B-C) = lift B - lift C := by
  apply ContinuousLinearMap.ext
  intro x
  simp [lift_apply]

lemma lift_smul (a : ℝ) (B : Mat m) : lift (a • B) = a • lift B := by
  apply ContinuousLinearMap.ext
  intro x
  simp [lift_apply]

lemma lift_sum {ι : Type} (s : Finset ι) (B : ι → Mat m) :
    lift (∑ i ∈ s, B i) = ∑ i ∈ s, lift (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lift_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha,Finset.sum_insert ha,lift_add,ih]

lemma lift_mul (B C : Mat m) : lift (B*C) = lift B * lift C := by
  apply ContinuousLinearMap.ext
  intro x
  change lift (B*C) x = lift B (lift C x)
  rw [lift_apply, lift_apply, lift_apply,adjoint_embed_embed]
  simp only [Matrix.toEuclideanLin,Matrix.toLpLin_apply,Matrix.mulVec_mulVec]

lemma P_lift (B : Mat m) : P m * lift B = lift B := by
  rw [← lift_one,← lift_mul,one_mul]

lemma lift_P (B : Mat m) : lift B * P m = lift B := by
  rw [← lift_one,← lift_mul,mul_one]

lemma lift_transpose (B : Mat m) : lift Bᵀ = star (lift B) := by
  have h : Bᵀ = star B := by ext; simp
  unfold lift
  rw [h,map_star,star_eq_adjoint,star_eq_adjoint,adjoint_comp,adjoint_comp,adjoint_adjoint]
  rfl

lemma norm_lift (B : Mat m) :
    ‖lift B‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin m) B‖ := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin m) B
  have h : lift B = embed m ∘L (L ∘L (embed m).adjoint) := rfl
  rw [h]
  refine (opNorm_comp_le ..).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) (norm_embed_le _)).trans ?_
  refine (opNorm_comp_le ..).trans ?_
  rw [adjoint.norm_map]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_embed_le _)

lemma lift_pos {B : Mat m} (h : B.PosSemidef) : (lift B).IsPositive := by
  have hp := (LinearMap.isPositive_toContinuousLinearMap_iff _).mpr
    (Matrix.isPositive_toEuclideanLin_iff.mpr h)
  have hc := hp.adjoint_conj (embed m).adjoint
  rw [adjoint_adjoint] at hc
  exact hc

lemma range_lift (B : Mat m) : LinearMap.range (lift B).toLinearMap =
    (LinearMap.range B.toEuclideanLin).map (embed m).toLinearMap := by
  change LinearMap.range ((embed m).toLinearMap.comp
    (B.toEuclideanLin.comp (embed m).adjoint.toLinearMap)) = _
  rw [LinearMap.range_comp,LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (adjoint_embed_surjective m))]

lemma lift_fin (B : Mat m) : FinRank (lift B) := by
  rw [FinRank,range_lift]
  infer_instance

lemma rank_lift (B : Mat m) : rank (lift B) = B.rank := by
  rw [rank,range_lift,← (Submodule.equivMapOfInjective (embed m).toLinearMap
    (embed_injective m) _).finrank_eq,Matrix.toEuclideanLin,Matrix.toLpLin_eq_toLin]
  exact (Matrix.rank_eq_finrank_range_toLin _ _ _).symm

lemma lift_e (B : Mat m) (j : Fin m) : lift B (e m j) = ∑ i, B i j • e m i := by
  rw [lift_apply,adjoint_embed_e,embed_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [Matrix.toEuclideanLin,Matrix.toLpLin_apply]

lemma compress_lift (B : Mat m) : compress m (lift B) = B := by
  ext i j
  change ⟪e m i,lift B (e m j)⟫ = B i j
  rw [lift_e]
  exact (e_orthonormal m).inner_right_fintype _ _

lemma lift_compress (m : ℕ) (B : Op) : lift (compress m B) = P m * B * P m := by
  apply ContinuousLinearMap.ext
  intro x
  have h : lift (compress m B) x = lift (compress m B) (P m x) := by
    change _ = (lift (compress m B) * P m) x
    rw [lift_P]
  rw [h,P_apply_sum,map_sum]
  change _ = P m (B (P m x))
  rw [P_apply_sum m x,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,map_smul,lift_e,P_apply_sum]
  rfl

end SC.Kernel
