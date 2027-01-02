import SphericalCodes.Interval.Arrays
import SphericalCodes.Limit.Gap

/-!
# Strong L² convergence and the second-order gap

The finite maximum is taken over the original labels. Passing from
operators to their kernels preserves the trace, the squared error of the
mixed block and the pointwise absolute value of each finite mixed block.
-/

noncomputable section
namespace SC.Interval
open Kernel Filter
open PaperStatements.Interval (ConvergenceCriterion GapBound SharpGap trace)

/-- The supremum in the statement is attained by two distinct labels. -/
theorem maximum_eq (Z : Limit.Sample 2) : PaperStatements.Interval.maximum Z = Gap.maximum Z := by
  obtain ⟨hc,ha⟩ := Gap.maximum_spec Z
  refine IsGreatest.csSup_eq ⟨ha,?_⟩
  rintro _ ⟨i,j,hij,rfl⟩
  exact hc.2 i j hij

lemma gap_eq (Z : Limit.Sample 2) : PaperStatements.Interval.gap Z = Limit.gap Z := by
  rw [PaperStatements.Interval.gap,maximum_eq,Limit.gap]

private lemma small_iff {X : ℕ → Limit.Sample 2} :
    PaperStatements.Interval.SmallMaximum X ↔ Gap.SmallMaximum X := by
  simp only [PaperStatements.Interval.SmallMaximum,maximum_eq,Gap.SmallMaximum,Gap.base]

theorem convergence_criterion : ConvergenceCriterion := by
  intro k hk X D A K d a b hs hg hc
  obtain ⟨hD,_,hK⟩ := aligned_iff.mp hg
  obtain ⟨hd,hb,ht⟩ := Limit.convergence_criterion k hk X _ _ _
    (scale_iff.mp hs) ((convergence_iff hg).mp hc)
  refine ⟨(Represents.strong_iff hD (represents_op d)).mp hd,
    (Represents.strong_iff hK (represents_op b)).mp hb,?_⟩
  simp only [fun n => trace_eq (hK n),trace_eq (represents_op b)]
  exact (strong_iff hg).trans ht

private lemma liminf_bound {a : ℝ} {u : ℕ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, a-ε ≤ u n) :
    (a : EReal) ≤ liminf (fun n => (u n : EReal)) atTop := by
  by_contra! hlt
  obtain ⟨t,ht,ha⟩ := EReal.exists_between_coe_real hlt
  apply ht.not_ge
  refine le_liminf_of_le (h := ?_)
  filter_upwards [h (a-t) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp ha))] with n hn
  rw [sub_sub_cancel] at hn
  exact EReal.coe_le_coe_iff.mpr hn

theorem gap_bound : GapBound := by
  intro X D A K d a b hs hg hc
  obtain ⟨_,hA,_⟩ := aligned_iff.mp hg
  obtain ⟨hm,hg',ho,hl⟩ := Limit.gap_bound X _ _ _ (scale_iff.mp hs) ((convergence_iff hg).mp hc)
  have ht := trace_eq (represents_op b)
  have hn (n : ℕ) := ((hA n).sub (represents_op a)).hsSq_eq
  refine ⟨?_,?_,?_,?_⟩
  · intro ε he
    simp only [gap_eq,ht]
    have hr := hm ε he
    simp only [hn] at hr
    exact hr
  · intro h
    simp only [gap_eq,ht]
    exact liminf_bound (hg' ((strong_iff hg).mp h))
  · intro h
    apply small_iff.mpr
    apply ho
    simp only [maximum_eq] at h
    exact h
  · intro h
    obtain ⟨habs,htr⟩ := hl (small_iff.mp h)
    rw [ht]
    refine ⟨?_,(strong_iff hg).trans htr⟩
    have hv (n : ℕ) : Represents (X n).absA |A n| := (hA n).abs_lift
    have hj := (represents_tensor one one).sub (represents_op b)
    rw [tensor_one] at hj
    exact (Represents.strong_iff hv hj).mp habs

theorem gap_sharp : SharpGap := by
  intro t ht hu
  obtain ⟨X,D,A,K,hs,hc,hp,htr,ha,hg⟩ := Limit.gap_sharp t ht hu
  obtain ⟨d,a,b,hd,hA,hk,_⟩ := (Kernel.admissible_iff ..).mp hp
  obtain ⟨D',A',K',hj⟩ := exists_aligned X
  rw [hd.unique_op (represents_op d),hA.unique_op (represents_op a),
    hk.unique_op (represents_op b)] at hc hp ha
  exact ⟨X,D',A',K',d,a,b,scale_iff.mpr hs,hj,(convergence_iff hj).mpr hc,
    (admissible_iff ..).mpr hp,(trace_eq hk).trans htr,(strong_iff hj).mpr ha,
    hg.congr fun _ => (gap_eq _).symm⟩

theorem strong_and_gap : PaperStatements.Theorem_7_3 :=
  ⟨convergence_criterion,gap_bound,gap_sharp⟩

end SC.Interval
