import PaperStatements
import SphericalCodes.Kernel.Admissible

/-!
# Passing between interval kernels and operators

For an admissible triple the projection onto the kernel of T is 1 − TQ.
This converts the operator formulation of the rank bound to the actual
nullspace in the interval statement. Uniqueness of the integral operator
also identifies the finite trace sums and the operator norm limits.
-/

noncomputable section
namespace SC.Limit
open Kernel Module MeasureTheory ContinuousLinearMap
open PaperStatements.Interval (Acts Pseudoinverse)

variable {T P Q D A K : Op}

lemma acts_iff (B : Op) (b : Square) : Acts B b ↔ B = integralOp b := by
  constructor
  · intro h
    apply ContinuousLinearMap.ext
    intro g
    apply Lp.ext
    have h' : ∀ᵐ x ∂μ, B g x = ∫ y, g y * b (x,y) ∂μ := h g
    filter_upwards [h', (represents_op b).apply_ae g] with x hx hy
    exact hx.trans hy.symm
  · rintro rfl
    exact (represents_op b).apply_ae

private lemma pseudoinverse (i : Inverse T P Q) : Pseudoinverse T Q := by
  change star Q = Q ∧ T * Q = Q * T ∧ T * Q * T = T ∧ Q * T * Q = Q
  refine ⟨i.qstar, i.tq.trans i.qt.symm, ?_, ?_⟩
  · rw [i.tq, sub_mul, one_mul, i.pt, sub_zero]
  · rw [i.qt, sub_mul, one_mul, i.pq, sub_zero]

private lemma inverse (hp : T.IsPositive) (hq : Pseudoinverse T Q) :
    Inverse T (1-T*Q) Q := by
  change star Q = Q ∧ T * Q = Q * T ∧ T * Q * T = T ∧ Q * T * Q = Q at hq
  obtain ⟨hs,hc,ht,hq⟩ := hq
  have ts : star T = T := hp.isSelfAdjoint
  have tp : (1-T*Q)*T = 0 := by rw [sub_mul,one_mul,ht,sub_self]
  have pq : (1-T*Q)*Q = 0 := by rw [sub_mul,one_mul,hc,hq,sub_self]
  have ps : star (1-T*Q) = 1-T*Q := by rw [star_sub,star_one,star_mul,ts,hs,hc]
  refine ⟨ps,hs,?_,?_,tp,?_,pq,?_,?_⟩
  · rw [mul_sub, mul_one, ← mul_assoc, tp, zero_mul, sub_zero]
  · simpa only [star_mul,ts,ps,star_zero] using congrArg star tp
  · simpa only [star_mul,hs,ps,star_zero] using congrArg star pq
  · rw [sub_sub_cancel]
  · rw [sub_sub_cancel,hc]

private lemma range_eq_kernel (i : Inverse T P Q) :
    LinearMap.range P.toLinearMap = LinearMap.ker T.toLinearMap := by
  ext f
  constructor
  · rintro ⟨g,rfl⟩
    change (T*P) g = 0
    rw [i.tp,zero_apply]
  · intro h
    change T f = 0 at h
    have ht := congrArg (fun R : Op => R f) i.qt
    change Q (T f) = f - P f at ht
    rw [h,map_zero] at ht
    exact ⟨f,(sub_eq_zero.mp ht.symm).symm⟩

private lemma vanish (i : Inverse T P Q) :
    A * P = 0 ↔ ∀ f, T f = 0 → A f = 0 := by
  constructor
  · intro h f hf
    have hm : f ∈ LinearMap.ker T.toLinearMap := hf
    rw [← range_eq_kernel i] at hm
    obtain ⟨g,rfl⟩ := hm
    change (A*P) g = 0
    rw [h,zero_apply]
  · intro h
    apply ContinuousLinearMap.ext
    intro f
    exact h (P f) (show (T*P) f = 0 by rw [i.tp,zero_apply])

lemma schur_iff (h : ℕ) (D A K : Op) :
    (∃ P Q, Schur h D A K P Q) ↔
    ∃ Q : Op,
      let T := 1-D
      let F := K - A * Q * star A
      T.IsPositive ∧ Pseudoinverse T Q ∧
      (∀ f : H, T f = 0 → A f = 0) ∧ F.IsPositive ∧
      FiniteDimensional ℝ (LinearMap.ker T.toLinearMap) ∧
      FiniteDimensional ℝ (LinearMap.range F.toLinearMap) ∧
      finrank ℝ (LinearMap.range F.toLinearMap) + h ≤ finrank ℝ (LinearMap.ker T.toLinearMap) := by
  constructor
  · rintro ⟨P,Q,s⟩
    refine ⟨Q,s.pos,pseudoinverse s.inv,(vanish s.inv).mp s.ap,s.residual,?_⟩
    rw [← range_eq_kernel s.inv]
    exact ⟨s.pfin,s.ffin,(Nat.le_sub_iff_add_le s.nullity).mp s.deficit⟩
  · rintro ⟨Q,hp,hq,ha,hf,ht,hfin,hd⟩
    have i := inverse hp hq
    rw [← range_eq_kernel i] at ht hd
    have hn := (Nat.le_add_left _ _).trans hd
    exact ⟨_,Q,hp,i,ht,hn,(vanish i).mpr ha,hf,hfin,(Nat.le_sub_iff_add_le hn).mpr hd⟩

end SC.Limit

namespace SC.Interval
open Kernel Filter
open PaperStatements.Interval (Acts OperatorLimit traceSet trace)

theorem admissible_iff (h : ℕ) (c : ℝ) (d a k : Square) :
    PaperStatements.Interval.Admissible h c d a k ↔
      Kernel.Admissible h c (integralOp d) (integralOp a) (integralOp k) := by
  rw [kernel_iff]
  constructor
  · rintro ⟨h₁,h₂,h₃,hd,hk,hc,D,A,K,Q,hD,hA,hK,s⟩
    obtain rfl := (Limit.acts_iff D d).mp hD
    obtain rfl := (Limit.acts_iff A a).mp hA
    obtain rfl := (Limit.acts_iff K k).mp hK
    exact ⟨h₁,h₂,h₃,hd,hk,(Limit.schur_iff ..).mpr ⟨Q,s⟩,hc⟩
  · intro t
    obtain ⟨Q,s⟩ := (Limit.schur_iff ..).mp t.schur
    exact ⟨t.bdD,t.bdA,t.bdK,t.symD,t.symK,t.four,integralOp d,integralOp a,integralOp k,Q,
      (Limit.acts_iff ..).mpr rfl,(Limit.acts_iff ..).mpr rfl,(Limit.acts_iff ..).mpr rfl,s⟩

lemma acts_eq {K : Op} {w : Square} (hw : Represents K w) (T : Op) :
    Acts T w ↔ T = K := by
  rw [Limit.acts_iff,hw.unique_op (represents_op w)]

theorem traceSet_eq {K : Op} {w : Square} (hw : Represents K w) :
    traceSet w = traces K := by
  ext s
  change (∃ T : Op, Acts T w ∧ s ∈ traces T) ↔ s ∈ traces K
  simp only [acts_eq hw,exists_eq_left]

theorem trace_eq {K : Op} {w : Square} (hw : Represents K w) :
    trace w = tr K :=
  congrArg sSup (traceSet_eq hw)

theorem limit_iff {B : ℕ → Op} {w : ℕ → Square} {K : Op} {u : Square}
    (h : ∀ n, Represents (B n) (w n)) (hu : Represents K u) :
    OperatorLimit w u ↔ Tendsto B atTop (nhds K) := by
  constructor
  · rintro ⟨T,L,hT,hL,ht⟩
    have h₁ : T = B := funext fun n => (acts_eq (h n) _).mp (hT n)
    have h₂ := (acts_eq hu _).mp hL
    rwa [h₁,h₂] at ht
  · exact fun ht => ⟨B,K,fun n => (h n).apply_ae,hu.apply_ae,ht⟩

end SC.Interval
