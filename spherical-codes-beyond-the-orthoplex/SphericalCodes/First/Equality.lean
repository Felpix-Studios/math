import SphericalCodes.First.Projection

/-! # The operator identity at equality -/
noncomputable section
namespace SC.First
open SC.Kernel ContinuousLinearMap
open scoped RealInnerProductSpace
variable {D A K R Q : Op}

lemma extended_inverse (p : Inverse (1-(J-K)) J Q) (hk : K one = 0) (hs : star K = K) :
    (1+K) * (Q+J) = 1 ∧ (Q+J) * (1+K) = 1 := by
  have he : 1+K = (1-(J-K))+J := by abel
  have ht : (1-(J-K))*J = 0 := by
    rw [sub_mul,one_mul,sub_mul,J_mul,const_mul hk,sub_zero,sub_self]
  have hu : J*(1-(J-K)) = 0 := by
    rw [mul_sub,mul_one,mul_sub,J_mul,mul_const hk hs,sub_zero,sub_self]
  constructor
  · rw [he,add_mul,mul_add,mul_add,p.tq,ht,p.pq,J_mul]; abel
  · rw [he,add_mul,mul_add,mul_add,p.qt,p.qp,hu,J_mul]; abel

lemma schur_square {W : Op} (hl : (1+K)*W = 1) (hr : W*(1+K) = 1)
    (hk : K = A*W*A) : A*A = K + K*K := by
  have hkw : K*W = 1-W := by rw [add_mul,one_mul] at hl; exact eq_sub_of_add_eq' hl
  have hwk : W*K = 1-W := by rw [mul_add,mul_one] at hr; exact eq_sub_of_add_eq' hr
  have hc : A*W = W*A := by
    have ha : K*W*A = A*(W*K) := by rw [hk]; simp only [mul_assoc]
    rw [hkw,hwk,sub_mul,mul_sub,one_mul,mul_one] at ha
    exact (sub_right_inj.mp ha).symm
  calc
    A*A = A*W*A*(1+K) := by
      rw [mul_assoc A W A,← hc,← mul_assoc A A W,mul_assoc,hr,mul_one]
    _ = _ := by rw [← hk,mul_add,mul_one]

/-- Necessary conditions after orienting the eigenfunction to be constant. -/
structure Normal (D A K : Op) : Prop where
  relation : D = J-K
  pos : K.IsPositive
  sym : star A = A
  k_one : K one = 0
  a_one : A one = 0
  square : A*A = K + K*K

lemma normal_of_fixed (ha : Admissible 1 1 D A K) (hu : D one = one) : Normal D A K := by
  obtain ⟨R,Q,p⟩ := ha.schur
  have hk := center_pos p
  obtain ⟨hd,hs⟩ := saturated_sides ha.signed hu hk
  have hr := projection_eq p hd hu
  subst R
  subst D
  have hk1 : K one = 0 := by
    rw [sub_apply,J_one] at hu
    exact sub_eq_self.mp hu
  have ha1 : A one = 0 := by rw [← J_one,← op_apply,p.ap,zero_apply]
  have hzero : rank (K - A * Q * star A) = 0 :=
    Nat.eq_zero_of_le_zero (p.deficit.trans (by rw [J_rank.2]))
  have hres := sub_eq_zero.mp ((rank_zero _ p.ffin).mp hzero)
  rw [hs] at hres
  obtain ⟨hl,hr⟩ := extended_inverse p.inv hk1 ha.symK
  refine ⟨rfl,hk,hs,hk1,ha1,schur_square hl hr ?_⟩
  rw [mul_add,p.ap,add_zero,hres]

theorem normal_form (ha : Admissible 1 1 D A K) :
    ∃ u : Sign, Admissible 1 1 (u.conj D) (A * u.op) K ∧ Normal (u.conj D) (A * u.op) K := by
  obtain ⟨u,hu⟩ := orient_exists ha
  exact ⟨u,u.orient ha,normal_of_fixed (u.orient ha) hu⟩

lemma Normal.cap (p : Normal D A K) (h : Four D A K 1) :
    Upper (K+A) 1 ∧ Upper (K-A) 1 := by
  constructor <;> intro f g hf hg
  · have ht := h 1 1 (by norm_num) (by norm_num) f g hf hg
    simp only [p.relation,p.sym,add_apply,sub_apply,smul_apply,inner_add_right,inner_sub_right,
      real_inner_smul_right,J_inner] at ht ⊢
    linarith only [ht]
  · have ht := h (-1) (-1) (by norm_num) (by norm_num) f g hf hg
    simp only [p.relation,p.sym,add_apply,sub_apply,smul_apply,inner_add_right,inner_sub_right,
      real_inner_smul_right,J_inner] at ht ⊢
    linarith only [ht]

end SC.First
