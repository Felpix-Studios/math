import SphericalCodes.Interval.Arrays
import SphericalCodes.Limit.Minimum

/-!
# Limit and recovery for kernels on the unit square

The arrays in the statement are the actual projected Grams, with one
permutation for the three blocks. The squared loss in the trace formula
is the ordinary L² norm squared on the square.
-/

noncomputable section
namespace SC.Interval
open Kernel Filter
open Limit (Sample)
open PaperStatements.Interval (Aligned Scale Convergence)

variable {h k : ℕ} {c : ℝ} {X : ℕ → Sample k} {D A K : ℕ → Square} {d a b : Square}

/-- Transfer all conclusions, without passing to any further subsequence. -/
theorem conclusion (hr : Aligned X D A K)
    (hc : Limit.Conclusion X h c (integralOp d) (integralOp a) (integralOp b)) :
    PaperStatements.Interval.Conclusion h c D A K d a b := by
  obtain ⟨hd,ha,hk⟩ := aligned_iff.mp hr
  have hD := represents_op d
  have hA := represents_op a
  have hK := represents_op b
  refine ⟨(admissible_iff ..).mpr hc.admissible,(Represents.weak_iff hd hD).mp hc.weakD,
    (Represents.weak_iff ha hA).mp hc.weakA,(Represents.weak_iff hk hK).mp hc.weakK,
    (Represents.strong_iff hk hK).mp hc.strongK,?_,?_,?_⟩
  · rw [trace_eq hK]
    exact hc.trace.congr fun n => by
      rw [trace_eq (hk n),((ha n).sub hA).hsSq_eq]
      rfl
  · rw [traceSet_eq hK]
    exact hc.traceClass
  · rw [trace_eq hK]
    exact hc.range

theorem all_limits (hh : 1 ≤ h) (hk : k = 2*h-1 ∨ k = 2*h) (c : ℝ) :
    PaperStatements.Interval.AllLimits h k c := by
  intro X D A K d a b ht hr hc
  exact conclusion hr (Limit.forward hh hk (scale_iff.mp ht) ((convergence_iff hr).mp hc))

theorem compactness (hh : 1 ≤ h) (hk : k = 2*h-1 ∨ k = 2*h) (c : ℝ) :
    PaperStatements.Interval.Compactness h k c := by
  intro X ht
  obtain ⟨φ,p,B,C,L,hφ,hc,hg⟩ := Limit.limit hh hk (scale_iff.mp ht)
  let Y := Limit.subsequence X φ p
  obtain ⟨D,A,K,hr⟩ := exists_aligned Y
  obtain ⟨d,a,b,hD,hA,hK,_⟩ := (Kernel.admissible_iff ..).mp hg.admissible
  rw [hD.unique_op (represents_op d),hA.unique_op (represents_op a),
    hK.unique_op (represents_op b)] at hc hg
  refine ⟨φ,p,D,A,K,d,a,b,hφ,?_,(convergence_iff hr).mpr hc,conclusion hr hg⟩
  intro n
  exact (grid_iff ..).mpr ((grid_id_iff ..).mp (hr n))

theorem recovery (hh : 1 ≤ h) (hk : k = 2*h-1 ∨ k = 2*h) (c : ℝ) :
    PaperStatements.Interval.Recovery h k c := by
  intro d a b ha
  obtain ⟨X,hx,ht,hs⟩ := Repeat.strong h k hh hk ((admissible_iff ..).mp ha)
  obtain ⟨D,A,K,hr⟩ := exists_aligned X
  exact ⟨X,D,A,K,hx,scale_iff.mpr ht,hr,(strong_iff hr).mpr hs⟩

theorem theorem_6_1 : PaperStatements.Theorem_6_1 := by
  refine ⟨Limit.minimum_and_limits,?_⟩
  intro h hh k hk c
  refine ⟨?_,compactness hh hk c,all_limits hh hk c,recovery hh hk c⟩
  intro d s x hd hs hx
  obtain ⟨X,ht,he⟩ := Limit.prepare_sequence (by omega : 0 < k) d s x hd hs hx
  exact ⟨X,scale_iff.mpr ht,he⟩

end SC.Interval
