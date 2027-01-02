import SphericalCodes.Kernel.Defs

/-! # Inversion on the fixed complement of the limiting kernel -/

noncomputable section
namespace SC.Residual
open Kernel Filter
open scoped Topology

variable {T P Q D : Op}

/-- The projection P is held fixed, even as T varies. -/
def sectionOp (T P : Op) : Op := (1-P)*T*(1-P) + P

def cutInv (T P : Op) : Op := Ring.inverse (sectionOp T P) - P

structure Restricted (T P Q : Op) : Prop where
  ps : star P = P
  pp : P*P = P
  qs : star Q = Q
  qp : Q*P = 0
  pq : P*Q = 0
  qt : Q*T*(1-P) = 1-P

lemma Restricted.id (q : Restricted (1-D) P Q) :
    Q - 1 = Q * D * (1-P) - P := by
  have h := q.qt
  rw [mul_sub Q 1 D,mul_one,sub_mul,mul_sub Q,mul_one,q.qp,sub_zero] at h
  conv_lhs => rw [sub_eq_iff_eq_add.mp h]
  abel

lemma Restricted.sandwich (q : Restricted T P Q) : Q*T*Q = Q := by
  have h := congrArg (fun B => B*Q) q.qt
  simpa only [mul_assoc,sub_mul,one_mul,q.pq,sub_zero] using h

lemma Restricted.positive (q : Restricted T P Q) (ht : T.IsPositive) : Q.IsPositive := by
  have h : (Q*T*star Q).IsPositive := ht.conj_adjoint Q
  rwa [q.qs,q.sandwich] at h

lemma Restricted.inverse (q : Restricted T P Q) (ht : T.IsPositive) (htp : T*P = 0) :
    Inverse T P Q := by
  have ht' : star T = T := ht.isSelfAdjoint
  have hpt : P*T = 0 := by simpa only [star_mul,q.ps,ht',star_zero] using congrArg star htp
  have hqt : Q*T = 1-P := by
    simpa only [mul_assoc,mul_sub,mul_one,htp,mul_zero,sub_zero] using q.qt
  refine ⟨q.ps,q.qs,q.pp,htp,hpt,q.qp,q.pq,?_,hqt⟩
  simpa only [star_mul,q.qs,ht',star_sub,star_one,q.ps] using congrArg star hqt

lemma cutInv_restricted (ht : T.IsPositive) (hp : IsStarProjection P)
    (hu : IsUnit (sectionOp T P)) : Restricted T P (cutInv T P) := by
  have pp : P*P = P := hp.isIdempotentElem
  have ps : star P = P := hp.isSelfAdjoint
  have ts : star T = T := ht.isSelfAdjoint
  have hs : star (sectionOp T P) = sectionOp T P := by
    simp only [sectionOp,star_add,star_mul,star_sub,star_one,ps,ts,mul_assoc]
  have qs : star (cutInv T P) = cutInv T P := by
    rw [cutInv,star_sub,← Ring.inverse_star,hs,ps]
  have sp : sectionOp T P * P = P := by
    rw [sectionOp,add_mul,mul_assoc,sub_mul 1 P P,one_mul,pp,sub_self,mul_zero,zero_add]
  have qp : cutInv T P * P = 0 := by
    rw [cutInv,sub_mul,pp]
    have h := congrArg (fun B => Ring.inverse (sectionOp T P) * B) sp
    rw [← mul_assoc,Ring.inverse_mul_cancel _ hu,one_mul] at h
    exact sub_eq_zero.mpr h.symm
  have pq : P * cutInv T P = 0 := by
    simpa only [star_mul,ps,qs,star_zero] using congrArg star qp
  have hps : P * sectionOp T P = P := by
    simpa only [star_mul,ps,hs] using congrArg star sp
  have hq : cutInv T P * sectionOp T P = 1-P := by
    rw [cutInv,sub_mul,Ring.inverse_mul_cancel _ hu,hps]
  refine ⟨ps,pp,qs,qp,pq,?_⟩
  rw [sectionOp,mul_add,qp,add_zero,← mul_assoc,← mul_assoc,mul_sub (cutInv T P),mul_one,qp,sub_zero] at hq
  exact hq

lemma cutInv_cont {Tn : ℕ → Op} (ht : Tendsto Tn atTop (𝓝 T))
    (hu : IsUnit (sectionOp T P)) :
    Tendsto (fun n => cutInv (Tn n) P) atTop (𝓝 (cutInv T P)) ∧
      ∀ᶠ n in atTop, IsUnit (sectionOp (Tn n) P) := by
  have hs : Tendsto (fun n => sectionOp (Tn n) P) atTop (𝓝 (sectionOp T P)) :=
    ((tendsto_const_nhds.mul ht).mul tendsto_const_nhds).add tendsto_const_nhds
  have hi : ContinuousAt Ring.inverse (sectionOp T P) := NormedRing.inverse_continuousAt hu.unit
  exact ⟨(hi.tendsto.comp hs).sub tendsto_const_nhds,
    hs.eventually (Units.isOpen.mem_nhds hu)⟩


/-- Fredholm's alternative supplies a bounded inverse after adding the
projection onto the kernel. This projection has finite rank by compactness. -/
theorem kernel_proj (ht : (1-D).IsPositive) (hc : IsCompactOperator D) :
    ∃ P : Op, IsStarProjection P ∧ FinRank P ∧ (1-D)*P = 0 ∧ IsUnit (sectionOp (1-D) P) := by
  let S := Module.End.eigenspace D.toLinearMap (1:ℝ)
  have hf : FiniteDimensional ℝ S := ContinuousLinearMap.finite_dimensional_eigenspace hc 1 one_ne_zero
  let p := S.starProjection
  have hs : IsStarProjection p := isStarProjection_starProjection
  have hp : FinRank p := by rw [FinRank,show p = S.starProjection from rfl,S.range_starProjection]; exact hf
  have dp : D*p = p := by
    apply ContinuousLinearMap.ext
    intro x
    simpa using (Module.End.mem_eigenspace_iff.mp (S.starProjection_apply_mem x))
  have tp : (1-D)*p = 0 := by rw [sub_mul,one_mul,dp,sub_self]
  refine ⟨p,hs,hp,tp,?_⟩
  have ps : star p = p := hs.isSelfAdjoint
  have ts : star (1-D) = 1-D := ht.isSelfAdjoint
  have pt : p*(1-D) = 0 := by simpa only [star_mul,ps,ts,star_zero] using congrArg star tp
  have pp : p*p = p := hs.isIdempotentElem
  have pd : p*D = p := by
    rw [mul_sub,mul_one,sub_eq_zero] at pt
    exact pt.symm
  have hp' : IsCompactOperator p := dp ▸ (show IsCompactOperator (D*p) from hc.comp_clm p)
  have hcp : IsCompactOperator (D-p) := hc.sub hp'
  have hu : (1:ℝ) ∈ resolventSet ℝ (D-p) := by
    refine (hcp.hasEigenvalue_or_mem_resolventSet one_ne_zero).resolve_left ?_
    intro hev
    obtain ⟨x,hx⟩ := hev.exists_hasEigenvector
    have he : (D-p) x = x := by simpa using hx.apply_eq_smul
    have hz : p x = 0 := by
      calc
        p x = (p*(D-p)) x := by change p x = p ((D-p) x); rw [he]
        _ = 0 := by rw [mul_sub,pd,pp,sub_self]; rfl
    have hm : x ∈ S := by
      change D x - p x = x at he
      rw [hz,sub_zero] at he
      exact Module.End.mem_eigenspace_iff.mpr (by rw [one_smul]; exact he)
    exact hx.2 ((Submodule.starProjection_eq_self_iff.mpr hm).symm.trans hz)
  rw [spectrum.mem_resolventSet_iff,map_one] at hu
  rw [sectionOp,sub_mul 1 p (1-D),one_mul,pt,sub_zero,mul_sub (1-D),mul_one,tp,
    sub_zero,show 1-D+p = 1-(D-p) by abel]
  exact hu

end SC.Residual
