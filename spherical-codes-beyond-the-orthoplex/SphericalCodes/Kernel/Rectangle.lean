import SphericalCodes.Kernel.Hilbert

/-! # From entry bounds to bounds on the limiting kernels -/

noncomputable section
namespace SC.Kernel
open ContinuousLinearMap Filter
open scoped RealInnerProductSpace Topology

lemma lift_inner {m : ℕ} (B : Mat m) (f g : H) :
    ⟪f,lift B g⟫ = ∑ i, ∑ j, ⟪e m i,f⟫ * (⟪e m j,g⟫ * B i j) := by
  have he : P m (lift B (P m g)) = lift B g := by
    change (P m * lift B * P m) g = _
    rw [P_lift,lift_P]
  calc
    _ = ⟪P m f,lift B (P m g)⟫ := by rw [P_inner,he]
    _ = _ := by
      simp only [P_apply_sum,sum_inner,map_sum,map_smul,real_inner_smul_left,inner_sum,
        real_inner_smul_right,lift_coefficient]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

lemma inner_one_sum {m : ℕ} (hm : 0 < m) (f : H) :
    ⟪f,one⟫ = (∑ i, ⟪e m i,f⟫) * (Real.sqrt m)⁻¹ := by
  conv_lhs => rw [← P_one hm,← P_inner m]
  simp only [P_apply_sum,sum_inner,real_inner_smul_left,e_one,Finset.sum_mul]

lemma upper_lift {m : ℕ} {s : ℝ} {B : Mat m} (hm : 0 < m) (h : ∀ i j, B i j ≤ s) :
    Upper (lift B) (m*s) := by
  intro f g hf hg
  rw [lift_inner,inner_one_sum hm,inner_one_sum hm]
  have hn : (0:ℝ) < m := Nat.cast_pos.mpr hm
  calc
    _ ≤ ∑ i, ∑ j, ⟪e m i,f⟫ * (⟪e m j,g⟫ * s) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h _ _)
        (inner_nn (e_nonneg j) hg)) (inner_nn (e_nonneg i) hf)
    _ = _ := by
      simp only [← Finset.mul_sum,← Finset.sum_mul]
      field_simp
      rw [Real.sq_sqrt hn.le]

lemma bound_lift {m : ℕ} {s : ℝ} {B : Mat m} (hm : 0 < m) (h : ∀ i j, |B i j| ≤ s) :
    Bound (lift B) (m*s) := by
  have he : -lift B = lift (-B) := by
    simpa [lift_zero] using (lift_sub (0:Mat m) B).symm
  refine ⟨upper_lift hm fun i j => (abs_le.mp (h i j)).2,?_⟩
  rw [he]
  exact upper_lift hm fun i j => neg_le.mpr ((abs_le.mp (h i j)).1)

lemma upper_limit {U : ℕ → Op} {s : ℕ → ℝ} {A : Op} {c : ℝ}
    (hu : Tendsto U atTop (𝓝 A)) (hs : Tendsto s atTop (𝓝 c))
    (hb : ∀ᶠ n in atTop, Upper (U n) (s n)) : Upper A c := by
  intro f g hf hg
  have h : Tendsto (fun n => ⟪f,U n g⟫) atTop (𝓝 ⟪f,A g⟫) :=
    (show Continuous (fun B : Op => ⟪f,B g⟫) by fun_prop).continuousAt.tendsto.comp hu
  exact le_of_tendsto_of_tendsto h ((hs.mul_const _).mul_const _) (hb.mono fun _ hn => hn f g hf hg)

lemma bound_limit {U : ℕ → Op} {s : ℕ → ℝ} {A : Op} {c : ℝ}
    (hu : Tendsto U atTop (𝓝 A)) (hs : Tendsto s atTop (𝓝 c))
    (hb : ∀ᶠ n in atTop, Bound (U n) (s n)) : Bound A c :=
  ⟨upper_limit hu hs (hb.mono fun _ h => h.1),upper_limit hu.neg hs (hb.mono fun _ h => h.2)⟩

lemma Bound.hs_le {B : Op} {c : ℝ} (hb : Bound B c) (hc : 0 ≤ c) : hs B ≤ c :=
  Real.sqrt_le_iff.mpr ⟨hc,hb.hsSq_le.2⟩

lemma norm_lift_le {m : ℕ} (B : Mat m) :
    ‖lift B‖ ≤ Real.sqrt (∑ i, ∑ j, B i j ^ 2) := by
  rw [← hsSq_lift]
  exact norm_le_hs (lift_fin B).hs

end SC.Kernel
