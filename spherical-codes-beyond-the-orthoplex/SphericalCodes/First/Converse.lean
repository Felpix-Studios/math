import SphericalCodes.First.Bounded

/-! # Admissibility of every reciprocal kernel -/
noncomputable section
namespace SC.First
open SC.Kernel ContinuousLinearMap
open scoped RealInnerProductSpace
variable {D A K V : Op}

lemma inverse_exists (hk : K.IsPositive) :
    ∃ W : Op, (1+K)*W = 1 ∧ W*(1+K) = 1 ∧ star W = W := by
  obtain ⟨u,hu⟩ := add_unit hk
  let W : Op := ↑(u⁻¹)
  have hl : (1+K)*W = 1 := by rw [← hu]; exact u.mul_inv
  have hr : W*(1+K) = 1 := by rw [← hu]; exact u.inv_mul
  refine ⟨W,hl,hr,?_⟩
  have ht := congrArg star hl
  rw [star_mul,star_add,star_one,hk.isSelfAdjoint.star_eq] at ht
  apply (add_unit hk).mul_right_cancel
  exact ht.trans hr.symm

lemma inverse_centered {W : Op} (hk : K.IsPositive) (h : K one = 0)
    (hl : (1+K)*W = 1) (hr : W*(1+K) = 1) (hs : star W = W) :
    Inverse (1-(J-K)) J (W-J) := by
  have he : 1-(J-K) = 1+K-J := by abel
  have hj : (1+K)*J = J := by rw [add_mul,one_mul,const_mul h,add_zero]
  have hj' : J*(1+K) = J := by rw [mul_add,mul_one,mul_const h hk.isSelfAdjoint,add_zero]
  have hw : W * J = J := by
    conv_lhs => rhs; rw [← hj]
    rw [← mul_assoc,hr,one_mul]
  have hw' : J * W = J := by
    conv_lhs => lhs; rw [← hj']
    rw [mul_assoc,hl,mul_one]
  rw [he]
  refine ⟨J_star,by rw [star_sub,hs,J_star],J_mul,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [sub_mul,mul_sub,hl,hr,hw,hw',hj,hj',J_mul,sub_self,sub_zero]

lemma Normal.four (p : Normal D A K) (h₁ : Upper (K+A) 1) (h₂ : Upper (K-A) 1) :
    Four D A K 1 := by
  intro σ τ hσ hτ f g hf hg
  specialize h₁ f g hf hg
  specialize h₂ f g hf hg
  simp only [p.relation,p.sym,add_apply,sub_apply,smul_apply,inner_add_right,inner_sub_right,
    real_inner_smul_right,J_inner] at h₁ h₂ ⊢
  rcases eq_or_eq_neg_of_abs_eq hσ with rfl|rfl <;>
    rcases eq_or_eq_neg_of_abs_eq hτ with rfl|rfl <;>
    linarith only [h₁,h₂]

lemma Normal.schur (p : Normal D A K) (hc : A*K = K*A) :
    ∃ Q, Schur 1 D A K J Q := by
  obtain ⟨W,hl,hr,hs⟩ := inverse_exists p.pos
  have hc' : A*(1+K) = (1+K)*A := by rw [mul_add,add_mul,mul_one,one_mul,hc]
  have he : K - A*(W-J)*star A = 0 := by
    rw [p.sym,mul_sub,const_mul p.a_one,sub_zero]
    apply sub_eq_zero.mpr
    apply (add_unit p.pos).mul_right_cancel
    rw [mul_assoc (A*W),hc',← mul_assoc,mul_assoc A W,hr,mul_one,p.square,mul_add,mul_one]
  have hpos : (1-J).IsPositive := by
    have hp := pos_square (show star (1-J) = 1-J by rw [star_sub,star_one,J_star])
    rwa [sub_mul,one_mul,mul_sub,mul_one,J_mul,sub_self,sub_zero] at hp
  have hz : FinRank (0:Op) := by
    rw [FinRank,LinearMap.range_eq_bot.mpr (show (0:Op).toLinearMap = 0 from rfl)]
    infer_instance
  refine ⟨W-J,?_,?_,J_rank.1,J_rank.2.ge,const_mul p.a_one,?_,?_,?_⟩
  · rw [p.relation,show 1-(J-K) = 1-J+K by abel]; exact hpos.add p.pos
  · rw [p.relation]; exact inverse_centered p.pos p.k_one hl hr hs
  · rw [he]; exact isPositive_zero
  · rw [he]; exact hz
  · rw [he,(rank_zero _ hz).mpr rfl]; exact Nat.zero_le _

theorem Parameter.admissible (p : Parameter V) :
    Admissible 1 1 (J-center V) (mixed V) (center V) := by
  have h := p.normal
  have hs := h.pos.isSelfAdjoint.star_eq
  have hb : Bounded (center V) := scaled_bounded (correction_bounded p.bounded p.sym) _
  have hc : mixed V * center V = center V * mixed V := by
    simp only [mixed,center,smul_mul_assoc,mul_smul_comm,smul_smul,correction_comm p.sym]
    norm_num
  obtain ⟨Q,hq⟩ := h.schur hc
  exact ⟨sub_J_bounded hb,scaled_bounded p.bounded _,hb,by rw [star_sub,J_star,hs],hs,
    ⟨_,_,hq⟩,h.four p.cap.1 p.cap.2⟩

/-- Theorem 7.1. The cost-one triples are precisely the reciprocal
kernels, up to multiplication by a measurable sign. -/
theorem first_iff : Admissible 1 1 D A K ↔
    ∃ (u : Sign) (V : Op), Parameter V ∧
      u.conj D = J-K ∧ A * u.op = mixed V ∧ K = center V := by
  constructor
  · intro ha
    obtain ⟨u,h,p⟩ := normal_form ha
    exact ⟨u,p.recover h⟩
  · rintro ⟨u,V,p,hd,ha,rfl⟩
    apply u.orient_iff.mp
    rw [hd,ha]
    exact p.admissible

end SC.First
