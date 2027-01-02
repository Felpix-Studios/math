import SphericalCodes.First.Equality
import SphericalCodes.Kernel.Hilbert

/-! # The surviving center trace -/
noncomputable section
namespace SC.First
open SC.Kernel ContinuousLinearMap Filter Finset
open scoped RealInnerProductSpace Topology
variable {D A K B : Op}

lemma Sign.hsSq_right (u : Sign) (B : Op) : hsSq (B*u.op) = hsSq B := by
  rw [hsSq,hsSq,star_mul,u.op_star,mul_assoc,← mul_assoc u.op,u.op_mul,one_mul]

lemma Sign.hsSq_left (u : Sign) (h : HS B) : hsSq (u.op*B) = hsSq B := by
  rw [← hsSq_star (h.mul_left _),star_mul,u.op_star,u.hsSq_right,hsSq_star h]

lemma Sign.hsSq_conj (u : Sign) (h : HS B) : hsSq (u.conj B) = hsSq B := by
  rw [Sign.conj,u.hsSq_right,u.hsSq_left h]

lemma J_grid {n : ℕ} (hn : 0 < n) : ∑ i, ⟪e n i,J (e n i)⟫ = 1 := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  simp only [J_inner,e_one,← sq,inv_pow,Real.sq_sqrt hn'.le,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ hn'.ne']

lemma trace_bound (hp : K.IsPositive) (hc : Upper K 1) :
    BddAbove (traces K) ∧ tr K ≤ 1 := by
  refine tr_bdd hp ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← J_grid hn]
  refine sum_le_sum fun i _ => ?_
  rw [J_inner]
  simpa only [one_mul] using hc _ _ (e_nonneg i) (e_nonneg i)

lemma Normal.upper (p : Normal D A K) (h : Four D A K 1) : Upper K 1 := by
  obtain ⟨h₁,h₂⟩ := p.cap h
  intro f g hf hg
  specialize h₁ f g hf hg
  specialize h₂ f g hf hg
  rw [add_apply,inner_add_right] at h₁
  rw [sub_apply,inner_sub_right] at h₂
  linarith only [h₁,h₂]

theorem surviving (ha : Admissible 1 1 D A K) : BddAbove (traces K) ∧ 0 ≤ tr K ∧ tr K ≤ 1 := by
  obtain ⟨_,hh,p⟩ := normal_form ha
  obtain ⟨ht,hb⟩ := trace_bound p.pos (p.upper hh.signed)
  exact ⟨ht,tr_nonneg ht,hb⟩

lemma Normal.defect (p : Normal D A K) (ha : Admissible 1 1 D A K) :
    hsSq A + 1 - tr K = hsSq D := by
  have hs := p.pos.isSelfAdjoint.star_eq
  have h : D * star D = A * star A + J - K := by
    rw [ha.symD,p.sym,p.square,p.relation,sub_mul,mul_sub,mul_sub,J_mul,
      const_mul p.k_one,mul_const p.k_one hs]
    abel
  have hk := tr_tendsto p.pos (surviving ha).1
  refine tendsto_nhds_unique (((hsSq_grid ha.bdA.hs).add
    (tendsto_const_nhds (x := (1:ℝ)))).sub hk) ((hsSq_grid ha.bdD.hs).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← J_grid hn]
  simp only [← inner_mul_star_self,h,sub_apply,add_apply,inner_sub_right,inner_add_right,
    sum_add_distrib,sum_sub_distrib]

/-- The two Hilbert–Schmidt identities hold before any change of orientation. -/
theorem hs_identities (ha : Admissible 1 1 D A K) :
    hsSq D = hsSq (J-K) ∧ hsSq A + 1 - tr K = hsSq (J-K) := by
  obtain ⟨u,hh,p⟩ := normal_form ha
  have h := p.defect hh
  rw [u.hsSq_right,p.relation] at h
  exact ⟨(u.hsSq_conj ha.bdD.hs).symm.trans (congrArg hsSq p.relation),h⟩

end SC.First
