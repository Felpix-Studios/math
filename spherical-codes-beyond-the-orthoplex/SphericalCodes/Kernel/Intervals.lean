import SphericalCodes.Kernel.Defs

/-! # Normalized interval indicators and rectangle tests -/

noncomputable section
namespace SC.Kernel
open MeasureTheory Set Filter
open scoped RealInnerProductSpace

lemma ind_inner {a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    ⟪ind a b,ind c d⟫ = max (min b d - max a c) 0 := by
  rw [ind,ind,L2.inner_indicatorConstLp_indicatorConstLp]
  have he : μ.real (Ioc a b ∩ Ioc c d) = volume.real (Ioc a b ∩ Ioc c d) := by
    rw [Measure.real,μ,Measure.restrict_apply (measurableSet_Ioc.inter measurableSet_Ioc),
      inter_eq_self_of_subset_left ((inter_subset_left).trans (Ioc_subset_Ioc ha hb))]
    rfl
  rw [he,Ioc_inter_Ioc,Real.volume_real_Ioc]
  simp

lemma one_eq : one = ind 0 1 := by
  apply Lp.ext
  refine (Lp.coeFn_const 2 μ (1:ℝ)).trans (EventuallyEq.trans ?_
    (indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioc)
      (hμs := measure_ne_top μ (Ioc (0:ℝ) 1)) (c := (1:ℝ))).symm)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))]
    with x hx
  exact (indicator_of_mem hx _).symm

lemma ind_nonneg (a b : ℝ) : 0 ≤ ind a b := by
  apply (Lp.coeFn_le _ _).mp
  unfold ind
  filter_upwards [Lp.coeFn_zero ℝ 2 μ,indicatorConstLp_coeFn (p := 2)
    (hs := measurableSet_Ioc) (hμs := measure_ne_top μ (Ioc a b)) (c := (1:ℝ))] with x hx hy
  rw [hx,hy]
  simp only [indicator,Pi.zero_apply]
  split <;> norm_num

lemma one_nonneg : 0 ≤ one := one_eq.symm ▸ ind_nonneg _ _

lemma one_inner : ⟪one,one⟫ = 1 := by
  rw [one_eq,ind_inner le_rfl le_rfl]
  norm_num

lemma one_norm : ‖one‖ = 1 := by
  nlinarith [show ‖one‖^2 = 1 by rw [← real_inner_self_eq_norm_sq,one_inner], norm_nonneg one]

lemma J_apply (x : H) : J x = ⟪one,x⟫ • one :=
  InnerProductSpace.rankOne_apply _ _ _

lemma inner_nn {f g : H} (hf : 0 ≤ f) (hg : 0 ≤ g) : 0 ≤ ⟪f,g⟫ := by
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [Lp.coeFn_zero ℝ 2 μ, (Lp.coeFn_le _ _).mpr hf,
    (Lp.coeFn_le _ _).mpr hg] with x hx ha hb
  rw [hx, Pi.zero_apply] at ha hb
  rw [Real.inner_apply]
  exact mul_nonneg ha hb

lemma right_le_one {m : ℕ} (i : Fin m) : ((i:ℝ)+1)/m ≤ 1 := by
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  rw [div_le_iff₀ hp,one_mul]
  exact_mod_cast i.isLt

lemma inner_cell {m : ℕ} (i : Fin m) :
    ⟪ind ((i:ℝ)/m) (((i:ℝ)+1)/m),one⟫ = 1/(m:ℝ) := by
  have hi : 0 ≤ (i:ℝ)/m := by positivity
  rw [one_eq,ind_inner hi (right_le_one i),min_eq_left (right_le_one i),max_eq_left hi,
    ← sub_div,add_sub_cancel_left,max_eq_left (by positivity)]

lemma e_one {m : ℕ} (i : Fin m) : ⟪e m i,one⟫ = (Real.sqrt m)⁻¹ := by
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  rw [e,real_inner_smul_left,inner_cell,← mul_div_assoc,mul_one,
    div_eq_iff (by positivity),inv_mul_eq_div,eq_div_iff (by positivity),Real.mul_self_sqrt hm.le]

lemma e_nonneg {m : ℕ} (i : Fin m) : 0 ≤ e m i := by
  apply (Lp.coeFn_le _ _).mp
  unfold e
  let v := ind ((i:ℝ)/m) (((i:ℝ)+1)/m)
  filter_upwards [Lp.coeFn_zero ℝ 2 μ,Lp.coeFn_smul (Real.sqrt m) v,
    (Lp.coeFn_le 0 v).mpr (ind_nonneg _ _)] with x h0 hs hv
  rw [h0,Pi.zero_apply] at hv
  rw [h0,hs]
  exact mul_nonneg (Real.sqrt_nonneg _) hv

private lemma e_off {m : ℕ} (i j : Fin m) (h : i < j) : ⟪e m i,e m j⟫ = 0 := by
  have hij : ((i:ℝ)+1)/m ≤ (j:ℝ)/m :=
    div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  rw [e,e,real_inner_smul_left,real_inner_smul_right,ind_inner (by positivity) (right_le_one i),
    max_eq_right (sub_nonpos.mpr ((min_le_left _ _).trans (hij.trans (le_max_right _ _)))),
    mul_zero,mul_zero]

lemma e_orthonormal (m : ℕ) : Orthonormal ℝ (e m) := by
  rw [orthonormal_iff_ite]
  intro i j
  split
  · subst j
    have hm : (0:ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
    rw [e,real_inner_smul_left,real_inner_smul_right,← mul_assoc,Real.mul_self_sqrt hm.le,
      ind_inner (by positivity) (right_le_one i),min_self,max_self,← sub_div,add_sub_cancel_left,
      max_eq_left (by positivity),mul_one_div_cancel hm.ne']
  · rcases lt_or_gt_of_ne ‹i ≠ j› with h | h
    · exact e_off i j h
    · exact (real_inner_comm ..).trans (e_off j i h)

lemma Upper.compress {B : Op} {c : ℝ} (hb : Upper B c) (m : ℕ) (i j : Fin m) :
    SC.Kernel.compress m B i j ≤ c / m := by
  have ht := hb _ _ (e_nonneg i) (e_nonneg j)
  rw [e_one,e_one,mul_assoc,← mul_inv,Real.mul_self_sqrt (by positivity),← div_eq_mul_inv] at ht
  exact ht

lemma Bound.compress {B : Op} {c : ℝ} (hb : Bound B c) (m : ℕ) (i j : Fin m) :
    |SC.Kernel.compress m B i j| ≤ c / m := by
  refine abs_le.mpr ⟨?_,hb.1.compress _ i j⟩
  simpa [SC.Kernel.compress,neg_le] using hb.2.compress m i j

end SC.Kernel
