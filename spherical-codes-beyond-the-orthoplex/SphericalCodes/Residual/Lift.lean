import SphericalCodes.Blocks.Projected
import SphericalCodes.Kernel.Lift

/-! # The paired dimension criterion on step kernels -/

noncomputable section
namespace SC.Residual
open Kernel Blocks EndStatement
open scoped Matrix

variable {m h : ℕ}

/-- Extend a step operator by the identity on the orthogonal complement. -/
private def extend (B : Mat m) : Op := (1-P m) + lift B

private lemma extend_sub (B : Mat m) : extend (1-B) = 1-lift B := by
  rw [extend,lift_sub,lift_one]; abel

private lemma extend_lift (B C : Mat m) : extend B * lift C = lift (B*C) := by
  rw [extend,add_mul,sub_mul,one_mul,P_lift,sub_self,zero_add,lift_mul]

private lemma lift_extend (B C : Mat m) : lift B * extend C = lift (B*C) := by
  rw [extend,mul_add,mul_sub,mul_one,lift_P,sub_self,zero_add,lift_mul]

private lemma extend_mul (B C : Mat m) : extend B * extend C = extend (B*C) := by
  have h : extend B * (1-P m) = 1-P m := by
    rw [mul_sub,mul_one,extend,add_mul,sub_mul,one_mul,P_mul,lift_P,sub_self,
      zero_add,add_sub_cancel_right]
  rw [show extend C = 1-P m+lift C from rfl,mul_add,h,extend_lift]
  rfl

private lemma extend_pos {B : Mat m} (hp : B.PosSemidef) : (extend B).IsPositive := by
  have h : IsStarProjection (P m) := ⟨P_mul m,P_star m⟩
  exact (ContinuousLinearMap.IsPositive.of_isStarProjection h.one_sub).add (lift_pos hp)

private lemma extend_inv {T : Mat m} (hT : T.IsHermitian) :
    Inverse (extend T) (lift (nullProj hT)) (extend (pinv hT)) := by
  constructor
  · rw [← lift_transpose,nullProj_symm]
  · rw [extend,star_add,star_sub,star_one,P_star,← lift_transpose,pinv_symm]
  · rw [← lift_mul,nullProj_idem]
  · rw [extend_lift,mul_nullProj,lift_zero]
  · rw [lift_extend,nullProj_mul,lift_zero]
  · rw [extend_lift,pinv_nullProj,lift_zero]
  · rw [lift_extend,nullProj_pinv,lift_zero]
  · rw [extend_mul,mul_pinv,extend_sub]
  · rw [extend_mul,pinv_mul,extend_sub]

theorem lift_schur {D A K : Mat m} (ht : (1-D).IsHermitian) (hh : h ≤ m)
    (hr : Realized (m-h) K A (1-D)) :
    ∃ P Q, Schur h (lift D) (lift A) (lift K) P Q := by
  have hh' : h ≤ Fintype.card (Fin m) := by simpa
  obtain ⟨hp,hn,ha,hf,hg⟩ := (paired_iff (K := K) (A := A) ht h hh').mp (by simpa)
  refine ⟨lift (nullProj ht),extend (pinv ht),?_,?_,lift_fin _,?_,?_,?_,?_,?_⟩
  · rw [← extend_sub]; exact extend_pos hp
  · rw [← extend_sub]; exact extend_inv ht
  · rwa [rank_lift]
  · rw [← lift_mul,ha,lift_zero]
  · rw [lift_extend,← lift_transpose,← lift_mul,← lift_sub]
    exact lift_pos hf
  · rw [lift_extend,← lift_transpose,← lift_mul,← lift_sub]
    exact lift_fin _
  · rwa [lift_extend,← lift_transpose,← lift_mul,← lift_sub,rank_lift,rank_lift]

theorem projected_schur {d n b : ℕ} {s δ : ℝ} {x : Fin n → Space d}
    {p : Pairing x δ m b} (Y : Projected p s) (hn : 2*d+2*h = n ∨ 2*d+2*h = n+1) :
    ∃ P Q, Schur h (lift (D Y)) (lift (A Y)) (lift (K Y)) P Q := by
  apply lift_schur (Matrix.isHermitian_one.sub (D_symm Y)) _ (realized Y hn)
  have ht := Y.R.finrank_add_finrank_orthogonal
  rw [Y.dim,finrank_euclideanSpace_fin] at ht
  have := p.count
  omega

end SC.Residual
