import SphericalCodes.Kernel.Lift

/-! # The operator norm of an equal step kernel -/

noncomputable section
namespace SC.Kernel

/-- On the normalized cell indicators the lift acts by the matrix itself.
Testing on this subspace gives the reverse norm inequality. -/
theorem norm_lift_eq {m : ℕ} (B : Mat m) :
    ‖lift B‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin m) B‖ := by
  refine le_antisymm (norm_lift B) (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_)
  intro x
  have h := (lift B).le_opNorm (embed m x)
  rw [lift_apply,adjoint_embed_embed,embed_norm,embed_norm] at h
  exact h

end SC.Kernel
