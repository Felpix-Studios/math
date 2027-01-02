import SphericalCodes.First.Trace
import SphericalCodes.First.Reciprocal

/-! # When finitely many tests exhaust the positive trace -/
noncomputable section
namespace SC.First
open SC.Kernel ContinuousLinearMap
open scoped RealInnerProductSpace
variable {m : ℕ} {K V : Op}

/-- Append a unit vector orthogonal to all cell indicators. -/
lemma augment {v : H} (hn : ‖v‖ = 1) (hv : ∀ i, ⟪e m i,v⟫ = 0) :
    Orthonormal ℝ (Fin.cons v (e m) : Fin (m+1) → H) := by
  rw [orthonormal_iff_ite]
  intro i j
  refine Fin.cases ?_ (fun r => ?_) i <;> refine Fin.cases ?_ (fun s => ?_) j
  · simp [hn]
  · rw [Fin.cons_zero,Fin.cons_succ,real_inner_comm,hv,if_neg (Ne.symm (Fin.succ_ne_zero s))]
  · simp [hv]
  · simpa using orthonormal_iff_ite.mp (e_orthonormal m) r s

lemma exhaust_zero (ht : BddAbove (traces K)) (hp : K.IsPositive)
    (he : ∑ i, ⟪e m i,K (e m i)⟫ = tr K)
    {x : H} (hx : ∀ i, ⟪e m i,x⟫ = 0) : ⟪x,K x⟫ = 0 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  have hxp := norm_pos_iff.mpr hx0
  let v := ‖x‖⁻¹ • x
  have hn : ‖v‖ = 1 := by simp [v,norm_smul,hxp.ne']
  have hv (i : Fin m) : ⟪e m i,v⟫ = 0 := by rw [show v = ‖x‖⁻¹ • x from rfl,real_inner_smul_right,hx,mul_zero]
  have hd := trace_le ht (augment hn hv)
  rw [Fin.sum_univ_succ] at hd
  simp only [Fin.cons_zero,Fin.cons_succ,he,add_le_iff_nonpos_left] at hd
  have hz : ⟪v,K v⟫ = 0 := le_antisymm hd (hp.inner_nonneg_right v)
  rw [show x = ‖x‖ • v by rw [show v = ‖x‖⁻¹ • x from rfl,smul_smul,mul_inv_cancel₀ hxp.ne',one_smul],
    map_smul,real_inner_smul_left,real_inner_smul_right,hz,mul_zero,mul_zero]

lemma exhaust_step (ht : BddAbove (traces K)) (hp : K.IsPositive)
    (he : ∑ i, ⟪e m i,K (e m i)⟫ = tr K)
    (hs : star V = V) (hk : ∀ x, ⟪x,K x⟫ = 0 → V x = 0) :
    V = lift (compress m V) := by
  have hv : V * P m = V := by
    apply ContinuousLinearMap.ext
    intro x
    have hx (i : Fin m) : ⟪e m i,x - P m x⟫ = 0 := by
      rw [inner_sub_right,← P_inner,P_e,sub_self]
    have h := hk _ (exhaust_zero ht hp he hx)
    rw [map_sub,sub_eq_zero] at h
    exact h.symm
  have hv' : P m * V = V := by
    simpa only [star_mul,P_star,hs] using congrArg star hv
  rw [lift_compress,hv',hv]

lemma pos_kernel (hp : K.IsPositive) {x : H} (h : ⟪x,K x⟫ = 0) : K x = 0 := by
  have ht := shifted_norm hp (le_refl _)
  have hx := ((‖K‖ • (1:Op) - K).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right ht (norm_nonneg x))
  have hy := pow_le_pow_left₀ (norm_nonneg _) hx 2
  rw [sub_apply,smul_apply,one_apply_eq_self,norm_sub_sq_real,real_inner_smul_left,h,
    norm_smul,Real.norm_eq_abs,abs_norm] at hy
  exact norm_eq_zero.mp (by nlinarith only [hy])

lemma Parameter.ker (p : Parameter V) (x : H) (hx : ⟪x,center V x⟫ = 0) : V x = 0 := by
  have hk := pos_kernel p.normal.pos hx
  have hs : ⟪x,(mixed V * mixed V) x⟫ = ‖mixed V x‖^2 := by
    simpa only [p.normal.sym] using inner_mul_star_self (mixed V) x
  rw [p.normal.square,add_apply,op_apply,hk,map_zero,add_zero,inner_zero_right] at hs
  have hz := norm_eq_zero.mp (sq_eq_zero_iff.mp hs.symm)
  rw [mixed,smul_apply] at hz
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

end SC.First
