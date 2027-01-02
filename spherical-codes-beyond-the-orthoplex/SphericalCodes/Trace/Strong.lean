import SphericalCodes.Kernel.Trace

/-!
# Strong convergence of positive centers

On a finite-dimensional compression, the eigenvalues of the difference
are bounded in absolute value by its operator norm. Their absolute sum is
at most the sum of the two positive traces. Taking the finite space large
enough to contain the test vectors and their images gives the estimate on
the whole space.
-/

noncomputable section
namespace SC.Kernel
open Module ContinuousLinearMap Filter
open scoped RealInnerProductSpace Topology

variable {A B : Op} {c : ℝ}

theorem Upper.tr_le (hu : Upper B c) (hp : B.IsPositive) :
    BddAbove (traces B) ∧ 0 ≤ tr B ∧ tr B ≤ c := by
  have ht : ∀ᶠ n in atTop, ∑ i, ⟪e n i,B (e n i)⟫ ≤ c := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => hu.compress n i i).trans ?_
    simp [mul_div_cancel₀ _ hn'.ne']
  obtain ⟨hb,he⟩ := tr_bdd hp ht
  exact ⟨hb, tr_nonneg hb, he⟩

private theorem sum_norm_sub_le (ha : A.IsPositive) (hb : B.IsPositive)
    (hta : BddAbove (traces A)) (htb : BddAbove (traces B))
    {n : ℕ} {u : Fin n → H} (hu : Orthonormal ℝ u) (V : Submodule ℝ H)
    [FiniteDimensional ℝ V] (hv : ∀ i, u i ∈ V) (hw : ∀ i, (A - B) (u i) ∈ V) :
    ∑ i, ‖(A - B) (u i)‖ ^ 2 ≤ ‖A - B‖ * (tr A + tr B) := by
  let T := (V.orthogonalProjectionOnto ∘L (A - B) ∘L V.subtypeL).toLinearMap
  have hs : T.IsSymmetric := by
    intro x y
    change ⟪V.orthogonalProjectionOnto ((A - B) x),y⟫ =
      ⟪x,V.orthogonalProjectionOnto ((A - B) y)⟫
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact (ha.isSymmetric.sub hb.isSymmetric) _ _
  let b := hs.eigenvectorBasis rfl
  let d := hs.eigenvalues rfl
  let v := fun j => (b j : H)
  have ho : Orthonormal ℝ v :=
    ⟨fun j => b.orthonormal.norm_eq_one j, fun _ _ h => b.orthonormal.inner_eq_zero h⟩
  have he (j) : T (b j) = d j • b j := by
    simpa only [RCLike.ofReal_real_eq_id,id_eq,b,d] using! hs.apply_eigenvectorBasis rfl j
  have hd (j) : d j = ⟪v j,(A - B) (v j)⟫ := by
    change d j = ⟪(b j : H),(A - B) (b j)⟫
    rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (b j)]
    change d j = ⟪b j,T (b j)⟫
    rw [he,real_inner_smul_right (b j) (b j) (d j),real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one]
    simp
  have hnorm (j) : |d j| ≤ ‖A - B‖ := by
    rw [hd]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [ho.norm_eq_one,one_mul]
    simpa only [ho.norm_eq_one,mul_one] using (A - B).le_opNorm (v j)
  have hsum : ∑ j, |d j| ≤ tr A + tr B := by
    refine le_trans ?_ (add_le_add (trace_le hta ho) (trace_le htb ho))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hd,sub_apply,inner_sub_right]
    exact abs_sub_le_iff.mpr (by constructor <;>
      linarith [ha.inner_nonneg_right (v j),hb.inner_nonneg_right (v j)])
  have hcoef (i j) : ⟪b j, (⟨(A - B) (u i),hw i⟩ : V)⟫ = d j * ⟪u i,v j⟫ := by
    let x : V := ⟨u i,hv i⟩
    have h : T x = ⟨(A - B) (u i),hw i⟩ :=
      Subtype.ext (Submodule.starProjection_eq_self_iff.mpr (hw i))
    rw [← h,← hs,he,real_inner_smul_left (b j) x (d j),real_inner_comm x]
    rfl
  calc
    _ = ∑ i, ∑ j, |d j| ^ 2 * ⟪u i,v j⟫ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have h := b.sum_sq_inner_right ⟨(A - B) (u i),hw i⟩
      simp only [hcoef,mul_pow] at h
      simp only [sq_abs]
      exact h.symm
    _ ≤ ∑ j, |d j| ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← Finset.mul_sum]
      refine mul_le_of_le_one_right (sq_nonneg _) ?_
      simpa only [Real.norm_eq_abs,sq_abs,ho.norm_eq_one,one_pow] using
        hu.sum_inner_products_le (s := Finset.univ) (v j)
    _ ≤ ‖A - B‖ * ∑ j, |d j| := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => by rw [sq]; gcongr; exact hnorm j
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)

theorem hsSq_sub_le_trace (ha : A.IsPositive) (hb : B.IsPositive)
    (hta : BddAbove (traces A)) (htb : BddAbove (traces B)) :
    HS (A - B) ∧ hsSq (A - B) ≤ ‖A - B‖ * (tr A + tr B) := by
  apply hs_of_bound
  intro n u hu
  rw [star_sub,ha.isSelfAdjoint,hb.isSelfAdjoint]
  let U := Submodule.span ℝ (Set.range u)
  let V := Submodule.span ℝ (Set.range fun i => (A - B) (u i))
  let _ : FiniteDimensional ℝ U := Module.Finite.span_of_finite ℝ (Set.finite_range _)
  let _ : FiniteDimensional ℝ V := Module.Finite.span_of_finite ℝ (Set.finite_range _)
  exact sum_norm_sub_le ha hb hta htb hu (U ⊔ V)
    (fun i => Submodule.mem_sup_left (Submodule.subset_span ⟨i,rfl⟩))
    (fun i => Submodule.mem_sup_right (Submodule.subset_span ⟨i,rfl⟩))

theorem strong_of_trace {A : ℕ → Op} {B : Op} {C : ℝ}
    (h : Tendsto A atTop (𝓝 B)) (hp : B.IsPositive) (hb : BddAbove (traces B))
    (ha : ∀ᶠ n in atTop, (A n).IsPositive ∧ BddAbove (traces (A n)) ∧ tr (A n) ≤ C) :
    Strong A B := by
  have ht := ((tendsto_iff_norm_sub_tendsto_zero.mp h).mul_const (C + tr B)).sqrt
  rw [zero_mul,Real.sqrt_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun n => hs_nonneg _) ?_ ht
  filter_upwards [ha] with n hn
  apply Real.sqrt_le_sqrt
  refine (hsSq_sub_le_trace hn.1 hp hn.2.1 hb).2.trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add_left hn.2.2 _) (norm_nonneg _)

end SC.Kernel
