import SphericalCodes.Compactness.Vectors
import SphericalCodes.Kernel.Lift

/-! # Lifting permuted rank-one approximations -/

noncomputable section
namespace SC.Compactness
open SC.Kernel Matrix InnerProductSpace Finset
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

variable {m r : ℕ}

theorem lift_vecMulVec (x y : Fin m → ℝ) :
    lift (vecMulVec x y) = rankOne ℝ (step x) (step y) := by
  let u : E m := WithLp.toLp 2 x
  let v : E m := WithLp.toLp 2 y
  have h : vecMulVec x y =
      toEuclideanLin.symm ((rankOne ℝ u v).toLinearMap) := by
    rw [symm_toEuclideanLin_rankOne]
    simp [u,v]
  apply ContinuousLinearMap.ext
  intro f
  rw [h,lift_apply,LinearEquiv.apply_symm_apply]
  change embed m (⟪v,(embed m).adjoint f⟫ • u) =
    ⟪embed m v, f⟫ • embed m u
  rw [map_smul,ContinuousLinearMap.adjoint_inner_right]

theorem permute_norm (p : Equiv.Perm (Fin m)) (B : Mat m) :
    ‖B.submatrix p p‖ ≤ ‖B‖ := by
  have h : B.submatrix p p = p.permMatrix ℝ * B * (p⁻¹).permMatrix ℝ := by
    rw [Equiv.Perm.permMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
      PEquiv.mul_toMatrix_toPEquiv]
    rfl
  rw [h]
  calc
    _ ≤ ‖p.permMatrix ℝ * B‖ * ‖(p⁻¹).permMatrix ℝ‖ := norm_mul_le _ _
    _ ≤ ‖p.permMatrix ℝ * B‖ :=
      mul_le_of_le_one_right (norm_nonneg _) (permMatrix_l2_opNorm_le p⁻¹)
    _ ≤ ‖p.permMatrix ℝ‖ * ‖B‖ := norm_mul_le _ _
    _ ≤ ‖B‖ := mul_le_of_le_one_left (norm_nonneg _) (permMatrix_l2_opNorm_le p)

theorem lift_error (p : Equiv.Perm (Fin m)) (B : Mat m) (x y : Fin r → Fin m → ℝ) :
    dist (lift (B.submatrix p p))
      (∑ j, rankOne ℝ (step (x j ∘ p)) (step (y j ∘ p))) ≤
      ‖B - ∑ j, vecMulVec (x j) (y j)‖ := by
  let A := ∑ j, vecMulVec (x j) (y j)
  have h : (B-A).submatrix p p = B.submatrix p p - ∑ j, vecMulVec (x j ∘ p) (y j ∘ p) := by
    ext i k
    simp [A,Matrix.sum_apply,vecMulVec]
  have hb : ‖lift ((B-A).submatrix p p)‖ ≤ ‖B-A‖ :=
    (norm_lift _).trans (permute_norm p (B-A))
  rw [h, lift_sub, lift_sum] at hb
  simpa only [dist_eq_norm, lift_vecMulVec] using hb

theorem rank_sum_compact (x y : Fin r → ℕ → H)
    (hx : ∀ i, IsCompact (closure (Set.range (x i))))
    (hy : ∀ i, IsCompact (closure (Set.range (y i)))) :
    IsCompact (closure (Set.range fun n => ∑ i, rankOne ℝ (x i n) (y i n))) := by
  let f (p : (Fin r → H) × (Fin r → H)) : Op := ∑ i, rankOne ℝ (p.1 i) (p.2 i)
  have hf : Continuous f := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((rankOne ℝ (F := H) (E := H)).continuous.comp
      ((continuous_apply i).comp continuous_fst)).clm_apply
        ((continuous_apply i).comp continuous_snd)
  apply (((isCompact_univ_pi hx).prod (isCompact_univ_pi hy)).image hf).closure_of_subset
  rintro _ ⟨n,rfl⟩
  exact ⟨(fun i => x i n, fun i => y i n),
    ⟨fun i _ => subset_closure (Set.mem_range_self n),
      fun i _ => subset_closure (Set.mem_range_self n)⟩, rfl⟩

end SC.Compactness
