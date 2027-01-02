import SphericalCodes.Growth.Majorant
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # The projection majorant for all nonnegative bounds and ranks -/

noncomputable section
namespace SC.Growth
open Finset Filter Matrix Real
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H X : Matrix ι ι ℝ}

lemma Projector.trace (hX : Projector X) : X.trace = X.rank := by
  have hp : IsIdempotentElem X.toLin' := by
    change X.toLin'.comp X.toLin' = _
    rw [← Matrix.toLin'_mul,hX.idem]
  rw [← X.trace_toLin'_eq,(LinearMap.IsIdempotentElem.isProj_range X.toLin' hp).trace]
  rfl

/-- Lemma 10.2, with a zero rank or a zero semidefinite upper
bound allowed. -/
theorem majorant {q : ℝ} {e : ι → ℝ} (hq : 0 ≤ q) (hX : Projector X)
    (hH : (Matrix.of (fun _ _ : ι => q) - H).PosSemidef)
    (he : ∀ i, 0 ≤ e i) (hdiag : ∀ i, -e i ≤ H i i)
    (hoff : ∀ i j, i ≠ j → 0 ≤ H i j) :
    ∑ i, ∑ j, (if i = j then 0 else H i j * |X i j|) ≤
      ∑ i, √((q + e i * X i i) * (q * X.rank + e i * X i i)) := by
  rcases Nat.eq_zero_or_pos X.rank with hr|hr
  · have hz := hX.psd.trace_eq_zero_iff.mp (by rw [hX.trace,hr,Nat.cast_zero])
    simp [hz]
  have hr' : 0 < (X.rank:ℝ) := by exact_mod_cast hr
  let f (u : ℝ) := ∑ i, √((u + e i * X i i) * (u * X.rank + e i * X i i))
  have hc : Continuous f := by unfold f; fun_prop
  apply ge_of_tendsto (hc.continuousWithinAt.tendsto (s := Set.Ioi q) (x := q))
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : q < u := hu
  have hdiff : (Matrix.of (fun _ _ : ι => u-q)).PosSemidef := by
    have h := (posSemidef_vecMulVec_self_star (fun _ : ι => (1:ℝ))).smul
      (sub_nonneg.mpr hu'.le)
    convert h using 1
    ext; simp [vecMulVec_apply]
  have hsum : (Matrix.of (fun _ _ : ι => u) - H).PosSemidef := by
    convert hH.add hdiff using 1
    ext; simp
  exact projection_majorant (hq.trans_lt hu') hr' hX hX.trace hsum he hdiag hoff

end SC.Growth
