import SphericalCodes.Kernel.Intervals

/-!
# The equal partition as a Hilbert subspace

The synthesis map is an isometry. In particular the adjoint extracts
normalized cell integrals, and synthesis after analysis is the orthogonal
projection onto the step functions of the partition.
-/

noncomputable section
namespace SC.Kernel
open ContinuousLinearMap
open scoped RealInnerProductSpace

lemma embed_apply (m : ℕ) (x : E m) : embed m x = ∑ i, x i • e m i := by
  simp [embed,sum_apply,InnerProductSpace.rankOne_apply,EuclideanSpace.inner_single_left]

lemma embed_single {m : ℕ} (i : Fin m) :
    embed m (EuclideanSpace.single i 1) = e m i := by
  simp [embed_apply,ite_smul]

lemma embed_norm (m : ℕ) (x : E m) : ‖embed m x‖ = ‖x‖ := by
  have h : ‖embed m x‖^2 = ‖x‖^2 := by
    rw [← real_inner_self_eq_norm_sq,embed_apply,(e_orthonormal m).inner_sum,
      EuclideanSpace.real_norm_sq_eq]
    simp [sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

lemma norm_embed_le (m : ℕ) : ‖embed m‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one (by simp [embed_norm])

lemma adjoint_embed_apply (m : ℕ) (x : H) (i : Fin m) :
    (embed m).adjoint x i = ⟪e m i,x⟫ := by
  rw [← embed_single,← adjoint_inner_right,EuclideanSpace.inner_single_left]
  simp

lemma adjoint_embed_embed (m : ℕ) (x : E m) : (embed m).adjoint (embed m x) = x := by
  ext i
  rw [adjoint_embed_apply,embed_apply]
  exact (e_orthonormal m).inner_right_fintype _ _

lemma adjoint_embed_e {m : ℕ} (i : Fin m) :
    (embed m).adjoint (e m i) = EuclideanSpace.single i 1 := by
  rw [← embed_single,adjoint_embed_embed]

lemma embed_injective (m : ℕ) : Function.Injective (embed m) :=
  Function.LeftInverse.injective (g := (embed m).adjoint) (adjoint_embed_embed m)

lemma adjoint_embed_surjective (m : ℕ) : Function.Surjective (embed m).adjoint :=
  fun x => ⟨_,adjoint_embed_embed m x⟩

lemma P_apply_sum (m : ℕ) (x : H) : P m x = ∑ i, ⟪e m i,x⟫ • e m i := by
  simp only [P,comp_apply,embed_apply,adjoint_embed_apply]

lemma P_star (m : ℕ) : star (P m) = P m := by
  rw [star_eq_adjoint,P,adjoint_comp,adjoint_adjoint]

lemma P_mul (m : ℕ) : P m * P m = P m := by
  apply ContinuousLinearMap.ext
  intro x
  change embed m ((embed m).adjoint (embed m ((embed m).adjoint x))) = _
  rw [adjoint_embed_embed]
  rfl

lemma P_e {m : ℕ} (i : Fin m) : P m (e m i) = e m i := by
  rw [P,comp_apply,adjoint_embed_e,embed_single]

lemma norm_P_le (m : ℕ) : ‖P m‖ ≤ 1 := by
  refine (opNorm_comp_le _ _).trans ?_
  rw [adjoint.norm_map]
  exact mul_le_one₀ (norm_embed_le _) (norm_nonneg _) (norm_embed_le _)

lemma P_norm_le (m : ℕ) (x : H) : ‖P m x‖ ≤ ‖x‖ :=
  ((P m).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_P_le _))

lemma P_inner (m : ℕ) (x y : H) : ⟪P m x,y⟫ = ⟪x,P m y⟫ := by
  have h : (P m).adjoint = P m := P_star m
  simpa only [h] using adjoint_inner_left (P m) y x

lemma P_inner_self (m : ℕ) (x : H) : ⟪x,P m x⟫ = ‖P m x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,P_inner m x (P m x)]
  change _ = ⟪x,(P m * P m) x⟫
  rw [P_mul]

lemma P_norm_sq (m : ℕ) (x : H) : ‖P m x‖^2 = ∑ i, ⟪e m i,x⟫^2 := by
  rw [← real_inner_self_eq_norm_sq,P_apply_sum,(e_orthonormal m).inner_sum]
  simp [sq]

lemma sub_P_norm_sq (m : ℕ) (x : H) : ‖x - P m x‖^2 = ‖x‖^2 - ‖P m x‖^2 := by
  rw [norm_sub_sq_real,P_inner_self]
  ring

end SC.Kernel
