import SphericalCodes.First.Saturation

/-! # Equality forces a one-dimensional nullspace -/
noncomputable section
namespace SC.First
open SC.Kernel ContinuousLinearMap
open scoped RealInnerProductSpace
variable {D A K B R Q : Op} {c : ℝ}

lemma rank_zero (B : Op) (hb : FinRank B) : rank B = 0 ↔ B = 0 := by
  unfold FinRank at hb
  rw [rank,Submodule.finrank_eq_zero,LinearMap.range_eq_bot]
  exact ⟨fun h => ContinuousLinearMap.ext (fun x => DFunLike.congr_fun h x),by rintro rfl; rfl⟩

lemma exists_unit (p : Schur 1 D A K R Q) : ∃ f : H, ‖f‖ = 1 ∧ D f = f := by
  have hr : ∃ x : H, R x ≠ 0 := by
    by_contra! h
    have hz : rank R = 0 := (rank_zero R p.pfin).mpr (ContinuousLinearMap.ext h)
    have := p.nullity
    omega
  obtain ⟨x,hx⟩ := hr
  have he : D (R x) = R x := by
    have ht : ((1-D)*R) x = 0 := by rw [p.inv.tp]; rfl
    rw [op_apply,sub_apply,one_apply_eq_self,sub_eq_zero] at ht
    exact ht.symm
  exact ⟨‖R x‖⁻¹ • R x,by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)],by rw [map_smul,he]⟩

lemma unit_test (p : Admissible 1 c D A K) {f : H} (hf : ‖f‖ = 1) (hd : D f = f) :
    1 ≤ c * ⟪|f|,one⟫^2 ∧ 0 ≤ ⟪|f|,one⟫ ∧ ⟪|f|,one⟫ ≤ 1 := by
  obtain ⟨R,Q,hq⟩ := p.schur
  have h := four_avg p.signed f f
  rw [hd,real_inner_self_eq_norm_sq,hf] at h
  have h1 := abs_real_inner_le_norm |f| one
  rw [norm_abs_eq_norm,hf,one_norm,mul_one] at h1
  exact ⟨by linarith only [h,(center_pos hq).inner_nonneg_right |f|],
    inner_nn (abs_nonneg _) one_nonneg,(abs_le.mp h1).2⟩

theorem cost_lower (p : Admissible 1 c D A K) : 1 ≤ c := by
  obtain ⟨R,Q,hq⟩ := p.schur
  obtain ⟨f,hf,hd⟩ := exists_unit hq
  obtain ⟨h₁,h₂,h₃⟩ := unit_test p hf hd
  have hc : 0 ≤ c := by
    by_contra! hn
    linarith only [h₁,mul_nonpos_of_nonpos_of_nonneg hn.le (sq_nonneg ⟪|f|,one⟫)]
  exact h₁.trans (mul_le_of_le_one_right hc (by nlinarith))

lemma orient_exists (p : Admissible 1 1 D A K) : ∃ u : Sign, u.conj D one = one := by
  obtain ⟨R,Q,hq⟩ := p.schur
  obtain ⟨f,hf,hd⟩ := exists_unit hq
  obtain ⟨h₁,h₂,h₃⟩ := unit_test p hf hd
  have hu : |f| = one := by
    have hz : ‖|f| - one‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real,norm_abs_eq_norm,hf,one_norm]
      nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
  let u : Sign := ⟨f,hu⟩
  have he : D (u.op one) = u.op one := by rw [u.op_one]; exact hd
  exact ⟨u,by rw [Sign.conj,op_apply,op_apply,he,u.op_op]⟩

lemma J_one : J one = one := by rw [J_apply,one_inner,one_smul]
lemma J_pos : J.IsPositive := InnerProductSpace.isPositive_rankOne_self _
lemma J_star : star J = J := J_pos.isSelfAdjoint
lemma J_mul : J * J = J := by
  apply ContinuousLinearMap.ext
  intro x
  rw [op_apply,J_apply x,map_smul,J_one]

lemma J_rank : FinRank J ∧ rank J = 1 := by
  have h : LinearMap.range J.toLinearMap = Submodule.span ℝ {one} := by
    ext y
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,(J_apply x).symm⟩
    · rintro ⟨a,rfl⟩
      exact ⟨a • one,show J (a • one) = _ by rw [map_smul,J_one]⟩
  have hne : one ≠ (0:H) := norm_ne_zero_iff.mp (one_norm ▸ one_ne_zero)
  unfold FinRank rank
  rw [h]
  exact ⟨inferInstance,finrank_span_singleton hne⟩

lemma const_mul (h : B one = 0) : B * J = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [op_apply,J_apply,map_smul,h,smul_zero,zero_apply]

lemma mul_const (h : B one = 0) (hs : star B = B) : J * B = 0 := by
  simpa only [star_mul,star_zero,J_star,hs] using congrArg star (const_mul h)

lemma fixed_const (hk : K.IsPositive) {x : H} (h : (J-K) x = x) : J x = x := by
  have hz : ‖J x - x‖^2 = 0 := by
    have he := congrArg (fun y => ⟪y,x⟫) h
    simp only [sub_apply,inner_sub_left,J_apply,real_inner_smul_left,real_inner_self_eq_norm_sq] at he
    rw [norm_sub_sq_real,J_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,one_norm,
      real_inner_smul_left]
    nlinarith only [he,hk.inner_nonneg_left x,
      (show ⟪one,x⟫^2 ≤ ‖x‖^2 by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [one_norm] using abs_real_inner_le_norm Kernel.one x) _)]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))

lemma projection_eq (p : Schur 1 D A K R Q) (hd : D = J-K) (hu : D one = one) :
    R = J := by
  have hr : J * R = R := by
    apply ContinuousLinearMap.ext
    intro x
    refine fixed_const (center_pos p) ?_
    have h : ((1-D) * R) x = 0 := by rw [p.inv.tp]; rfl
    rw [op_apply,sub_apply,one_apply_eq_self,sub_eq_zero,hd] at h
    exact h.symm
  have hr' : R * J = R := by
    simpa only [star_mul,J_star,p.inv.pstar] using congrArg star hr
  have ht : (1-D) * J = 0 := const_mul (by rw [sub_apply,one_apply_eq_self,hu,sub_self])
  have he : (1-R) * J = 0 := by rw [← p.inv.qt,mul_assoc,ht,mul_zero]
  rw [sub_mul,one_mul,hr',sub_eq_zero] at he
  exact he.symm

end SC.First
