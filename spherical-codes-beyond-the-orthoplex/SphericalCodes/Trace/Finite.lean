import SphericalCodes.Trace.Basic

/-!
# Continuity of trace at bounded rank

Project the test vectors onto a space containing the range. Their squared
norms then sum to at most its dimension. No common support is required for
the sequence.
-/

noncomputable section
namespace SC.Kernel
open Module Filter
open scoped RealInnerProductSpace Topology

variable {A B : Op} {n : ℕ} {u : Fin n → H}

theorem trace_test_le (A : Op) (hu : Orthonormal ℝ u) (V : Submodule ℝ H)
    [FiniteDimensional ℝ V] (hv : ∀ i, A (u i) ∈ V) :
    ∑ i, ⟪u i,A (u i)⟫ ≤ (finrank ℝ V : ℝ) * ‖A‖ := by
  let b := stdOrthonormalBasis ℝ V
  have hb := ortho_coe_basis V
  calc
    _ = ∑ i, ∑ j, ⟪u i,(b j : H)⟫ * ⟪u i,star A (b j)⟫ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have h := b.sum_inner_mul_inner (V.orthogonalProjectionOnto (u i)) ⟨A (u i),hv i⟩
      simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right] at h
      simp_rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        ← real_inner_comm (A (u i))]
      exact h.symm
    _ ≤ ∑ _ : Fin (finrank ℝ V), ‖A‖ := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ => ?_
      have h (x : H) : Real.sqrt (∑ i, ⟪u i,x⟫ ^ 2) ≤ ‖x‖ := by
        apply Real.sqrt_le_iff.mpr
        exact ⟨norm_nonneg _,by simpa only [Real.norm_eq_abs, sq_abs] using
          hu.sum_inner_products_le (s := Finset.univ) x⟩
      refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
      refine (mul_le_mul (h _) (h _) (Real.sqrt_nonneg _) (norm_nonneg _)).trans ?_
      refine (mul_le_mul_of_nonneg_left ((star A).le_opNorm _) (norm_nonneg _)).trans ?_
      have hj : ‖(b j : H)‖ = 1 := hb.norm_eq_one j
      rw [hj, op_norm_star, mul_one, one_mul]
    _ = _ := by simp

theorem FinRank.tr_bdd (hA : FinRank A) : BddAbove (traces A) := by
  let V := LinearMap.range A.toLinearMap
  let _ : FiniteDimensional ℝ V := hA
  refine ⟨(finrank ℝ V : ℝ) * ‖A‖, ?_⟩
  rintro _ ⟨n,u,hu,rfl⟩
  exact trace_test_le A hu V fun i => ⟨u i,rfl⟩

theorem tr_sub_le (hA : FinRank A) (hB : FinRank B) :
    tr A - tr B ≤ ((rank A : ℝ) + rank B) * ‖A - B‖ := by
  let U := LinearMap.range A.toLinearMap
  let V := LinearMap.range B.toLinearMap
  let _ : FiniteDimensional ℝ U := hA
  let _ : FiniteDimensional ℝ V := hB
  apply sub_le_iff_le_add.mpr
  apply csSup_le ⟨_, traces_zero_mem _⟩
  rintro _ ⟨n,u,hu,rfl⟩
  have h := trace_test_le (A - B) hu (U ⊔ V) fun i =>
    Submodule.sub_mem _ (Submodule.mem_sup_left (show A (u i) ∈ U from ⟨_,rfl⟩))
      (Submodule.mem_sup_right (show B (u i) ∈ V from ⟨_,rfl⟩))
  simp only [sub_apply, inner_sub_right, Finset.sum_sub_distrib] at h
  refine (sub_le_iff_le_add.mp h).trans (add_le_add ?_ (trace_le hB.tr_bdd hu))
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact_mod_cast Submodule.finrank_add_le_finrank_add_finrank U V

theorem tr_tendsto_of_rank {F : ℕ → Op} {r : ℕ} (h : Tendsto F atTop (𝓝 B))
    (hB : FinRank B) (hf : ∀ᶠ n in atTop, FinRank (F n) ∧ rank (F n) ≤ r) :
    Tendsto (fun n => tr (F n)) atTop (𝓝 (tr B)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hb := (tendsto_const_nhds (x := (r : ℝ) + rank B)).mul
    (tendsto_iff_norm_sub_tendsto_zero.mp h)
  rw [mul_zero] at hb
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [hf] with n hn
  rw [Real.norm_eq_abs]
  refine (abs_le.mpr ⟨?_,tr_sub_le hn.1 hB⟩).trans ?_
  · rw [neg_le, neg_sub, add_comm, norm_sub_rev]
    exact tr_sub_le hB hn.1
  · exact mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr hn.2) _) (norm_nonneg _)

end SC.Kernel
