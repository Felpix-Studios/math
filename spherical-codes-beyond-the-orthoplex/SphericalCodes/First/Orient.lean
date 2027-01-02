import SphericalCodes.First.Tests

/-! # Orientation preserves admissibility at every cost -/
noncomputable section
namespace SC.First
open SC.Kernel ContinuousLinearMap
open scoped RealInnerProductSpace
variable {D A K B R Q : Op} {c : ℝ} {h : ℕ}

lemma pos_conj (hp : B.IsPositive) (U : Op) : (U * B * star U).IsPositive :=
  hp.conj_adjoint U

lemma inverse_pos (hp : B.IsPositive) (hi : Inverse B R Q) : Q.IsPositive := by
  have hq := pos_conj hp Q
  rwa [hi.qstar,hi.qt,sub_mul,one_mul,hi.pq,sub_zero] at hq

lemma center_pos (p : Schur h D A K R Q) : K.IsPositive := by
  have hp := p.residual.add (pos_conj (inverse_pos p.pos p.inv) A)
  rwa [sub_add_cancel] at hp

namespace Sign
variable (u : Sign)

def conj (B : Op) := u.op * B * u.op

lemma conj_conj (B : Op) : u.conj (u.conj B) = B := by
  rw [conj,conj,← mul_assoc,← mul_assoc,u.op_mul,one_mul,mul_assoc,u.op_mul,mul_one]

lemma conj_star (B : Op) : star (u.conj B) = u.conj (star B) := by
  rw [conj,conj,star_mul,star_mul,u.op_star,mul_assoc]

lemma conj_mul (A B : Op) : u.conj A * u.conj B = u.conj (A*B) := by
  simp only [conj,mul_assoc]
  rw [← mul_assoc u.op u.op,u.op_mul,one_mul]

lemma conj_zero : u.conj 0 = 0 := by rw [conj,mul_zero,zero_mul]

lemma conj_sub (B : Op) : u.conj (1-B) = 1-u.conj B := by
  rw [conj,conj,mul_sub,mul_one,sub_mul,u.op_mul]

lemma conj_dim_le (hp : FinRank B) : FinRank (u.conj B) ∧ rank (u.conj B) ≤ rank B := by
  have hi : Function.Surjective u.op.toLinearMap := fun x => ⟨u.op x,u.op_op x⟩
  have hr : LinearMap.range (u.conj B).toLinearMap =
      (LinearMap.range B.toLinearMap).map u.op.toLinearMap := by
    change LinearMap.range ((u.op.toLinearMap.comp B.toLinearMap).comp u.op.toLinearMap) = _
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hi),LinearMap.range_comp]
  unfold FinRank at hp
  unfold FinRank rank
  rw [hr]
  exact ⟨inferInstance,Submodule.finrank_map_le _ _⟩

lemma conj_dim (hp : FinRank B) : FinRank (u.conj B) ∧ rank (u.conj B) = rank B := by
  obtain ⟨hf,hl⟩ := u.conj_dim_le hp
  have hg := (u.conj_dim_le hf).2
  rw [u.conj_conj] at hg
  exact ⟨hf,le_antisymm hl hg⟩

lemma conj_inv (p : Inverse B R Q) : Inverse (u.conj B) (u.conj R) (u.conj Q) := by
  constructor <;> simp only [u.conj_star,u.conj_mul,p.pstar,p.qstar,p.pp,p.tp,p.pt,
    p.qp,p.pq,p.tq,p.qt,u.conj_zero,u.conj_sub]

lemma orient_schur (p : Schur h D A K R Q) :
    Schur h (u.conj D) (A * u.op) K (u.conj R) (u.conj Q) := by
  have he : A * u.op * u.conj Q * star (A * u.op) = A * Q * star A := by
    simp only [conj,star_mul,u.op_star,mul_assoc]
    rw [← mul_assoc u.op u.op,u.op_mul,one_mul,← mul_assoc u.op u.op,u.op_mul,one_mul]
  have hr := u.conj_dim p.pfin
  refine ⟨?_,?_,hr.1,?_,?_,?_,?_,?_⟩
  · have hp := pos_conj p.pos u.op
    rw [u.op_star] at hp
    rw [← u.conj_sub]
    exact hp
  · rw [← u.conj_sub]
    exact u.conj_inv p.inv
  · rw [hr.2]
    exact p.nullity
  · rw [conj,← mul_assoc,← mul_assoc,mul_assoc A u.op u.op,u.op_mul,mul_one,p.ap,zero_mul]
  · rw [he]; exact p.residual
  · rw [he]; exact p.ffin
  · rw [he,hr.2]; exact p.deficit

theorem orient (p : Admissible h c D A K) : Admissible h c (u.conj D) (A * u.op) K := by
  obtain ⟨R,Q,hq⟩ := p.schur
  exact ⟨bound_conj p.bdD u,bound_right p.bdA u,p.bdK,by rw [u.conj_star,p.symD],
    p.symK,⟨_,_,u.orient_schur hq⟩,four_orient p.signed u⟩

theorem orient_iff : Admissible h c (u.conj D) (A*u.op) K ↔ Admissible h c D A K := by
  refine ⟨fun h => ?_,u.orient⟩
  simpa only [u.conj_conj,mul_assoc,u.op_mul,mul_one] using u.orient h

end Sign
end SC.First
