import SphericalCodes.Residual.Inverse
import SphericalCodes.Residual.Rank

/-! # Transfer of the Schur residual to a fixed complement -/

noncomputable section
namespace SC.Residual
open Kernel

variable {h : ℕ} {D T A K P Q U R : Op}

lemma inv_pos (ht : T.IsPositive) (i : Inverse T P Q) : Q.IsPositive := by
  have h : (Q*T*star Q).IsPositive := ht.conj_adjoint Q
  rwa [i.qstar,i.qt,sub_mul,one_mul,i.pq,sub_zero] at h

lemma schur_pos (s : Schur h D A K P Q) : K.IsPositive := by
  have hp : (A*Q*star A).IsPositive := (inv_pos s.pos s.inv).conj_adjoint A
  simpa only [sub_add_cancel] using s.residual.add hp

private lemma transfer_identity (ht : T.IsPositive) (i : Inverse T P Q)
    (ha : A*P = 0) (q : Restricted T U R) :
    let X := 1-R*T
    A*X*Q*star (A*X) = A*Q*star A - A*R*star A := by
  let X := 1-R*T
  have xp : X*P = P := by rw [show X = 1-R*T from rfl,sub_mul,one_mul,mul_assoc,i.tp,mul_zero,sub_zero]
  have xr : X*R = 0 := by rw [show X = 1-R*T from rfl,sub_mul,one_mul,q.sandwich,sub_self]
  have sp : P*star A = 0 := by simpa only [star_mul,i.pstar,star_zero] using congrArg star ha
  have h1 : A*X*Q*T*R = 0 := by
    rw [mul_assoc (A*X) Q T,i.qt,mul_sub,mul_one,mul_assoc A X P,xp,ha,sub_zero,
      mul_assoc,xr,mul_zero]
  have h2 : X*Q*star A = Q*star A - R*star A := by
    unfold X
    rw [sub_mul,one_mul,mul_assoc R T Q,i.tq,sub_mul,mul_assoc R,sub_mul,one_mul,sp,sub_zero]
  have ts : star T = T := ht.isSelfAdjoint
  have xs : star X = 1-T*R := by rw [show X = 1-R*T from rfl,star_sub,star_one,star_mul,ts,q.qs]
  change A*X*Q*star (A*X) = _
  rw [star_mul,xs,← mul_assoc,mul_sub,mul_one,← mul_assoc,h1,sub_zero,
    mul_assoc A X Q,mul_assoc A (X*Q),h2,mul_sub,← mul_assoc,← mul_assoc]

/-- The extra positive term introduced by fixing U has rank at most
rank U minus rank P, exactly the change in the available dimension. -/
theorem transfer (s : Schur h D A K P Q) (hu : FinRank U) (q : Restricted (1-D) U R) :
    h ≤ rank U ∧ (K - A*R*star A).IsPositive ∧ FinRank (K - A*R*star A) ∧
      rank (K - A*R*star A) ≤ rank U - h := by
  let X := 1-R*(1-D)
  have xp : X*P = P := by
    unfold X
    rw [sub_mul,one_mul,mul_assoc,s.inv.tp,mul_zero,sub_zero]
  have xu : X*U = X := by
    have hz : X*(1-U) = 0 := by
      unfold X
      rw [sub_mul,one_mul,q.qt,sub_self]
    rw [mul_sub,mul_one,sub_eq_zero] at hz
    exact hz.symm
  obtain ⟨hf,hr⟩ := rank_loss hu xu xp s.ap
  have hp : (A*X*Q*star (A*X)).IsPositive := (inv_pos s.pos s.inv).conj_adjoint (A*X)
  have hid : K - A*R*star A = K - A*Q*star A + A*X*Q*star (A*X) := by
    rw [show A*X*Q*star (A*X) = _ from transfer_identity s.pos s.inv s.ap q]; abel
  obtain ⟨hg,hm⟩ := rank_add_mul s.ffin hf (Q*star (A*X))
  rw [← mul_assoc (A*X)] at hg hm
  have hn := s.nullity
  have hd := s.deficit
  rw [hid]
  exact ⟨by omega,s.residual.add hp,hg,by omega⟩

end SC.Residual
