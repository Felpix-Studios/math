import Mathlib

/-!
# Moving a timelike axis

At the point of least norm, one direction suffices for each inactive
constraint. The direction `y j - t j • v` preserves every other
half-space for a small step. This works for arbitrary families in a
Hilbert space with nonpositive off-diagonal Lorentz products.
-/

noncomputable section
namespace GS.Time
open Filter
open scoped RealInnerProductSpace Topology

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (y : ι → E) (t : ι → ℝ)

private def region : Set E := {v | ∀ i, ⟪v,y i⟫ ≤ t i}

private lemma closed_region : IsClosed (region y t) := by
  rw [region, Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

private lemma convex_region : Convex ℝ (region y t) := by
  intro u hu v hv a b ha hb hab i
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hu i) ha)
    (mul_le_mul_of_nonneg_left (hv i) hb)).trans_eq (by rw [← add_mul,hab,one_mul])

private lemma inward (h : ∀ i j, i ≠ j → ⟪y i,y j⟫ ≤ t i * t j)
    {v : E} (hv : v ∈ region y t) (j : ι) (hj : ⟪v,y j⟫ < t j) :
    ∃ δ : ℝ, 0 < δ ∧ v + δ • (y j - t j • v) ∈ region y t := by
  have small : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ * t j < 1 :=
    (tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_id.mul continuous_const).tendsto 0)).eventually_lt_const (by simp)
  have own : ∀ᶠ δ : ℝ in 𝓝[>] 0, ⟪v + δ • (y j - t j • v), y j⟫ < t j := by
    have hc : Continuous fun δ : ℝ => ⟪v + δ • (y j - t j • v), y j⟫ := by fun_prop
    exact (tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)).eventually_lt_const (by simpa)
  obtain ⟨δ,hδ,h₁,h₂⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from
    self_mem_nhdsWithin).and (small.and own)).exists
  refine ⟨δ,hδ,fun i => ?_⟩
  by_cases he : j = i
  · subst i
    exact h₂.le
  rw [inner_add_left,real_inner_smul_left,inner_sub_left,real_inner_smul_left]
  linarith only [mul_le_mul_of_nonneg_left (hv i) (sub_nonneg.mpr h₁.le),
    mul_le_mul_of_nonneg_left (h j i he) hδ.le]

/-- Lemma 3.1 with weak off-diagonal signs and arbitrary Hilbert space. -/
theorem move_hilbert [CompleteSpace E] (h : ∀ i j, i ≠ j → ⟪y i,y j⟫ ≤ t i * t j)
    (w : E) (hw : ‖w‖ < 1) (hf : ∀ i, ⟪w,y i⟫ ≤ t i) :
    ∃ v : E, ‖v‖ < 1 ∧ ∀ i, 0 ≤ (t i - ⟪v,y i⟫) / Real.sqrt (1-‖v‖^2) ∧
      (t i - ⟪v,y i⟫) / Real.sqrt (1-‖v‖^2) ≤ max 0 (t i) := by
  obtain ⟨v,hv,he⟩ := exists_norm_eq_iInf_of_complete_convex
    (K := region y t) ⟨w,hf⟩ (closed_region y t).isComplete (convex_region y t) 0
  have hn : ‖v‖ < 1 := by
    have hi := he.le.trans (ciInf_le (show BddBelow
      (Set.range (fun z : region y t => ‖(0:E) - z.val‖)) from
      ⟨0,Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩) ⟨w,hf⟩)
    exact lt_of_le_of_lt (by simpa using hi) hw
  have hp := (norm_eq_iInf_iff_real_inner_le_zero (convex_region y t) hv).mp he
  have hs : 0 < 1-‖v‖^2 := by nlinarith [norm_nonneg v]
  have hq : 0 < Real.sqrt (1-‖v‖^2) := Real.sqrt_pos.mpr hs
  refine ⟨v,hn,fun j => ⟨div_nonneg (sub_nonneg.mpr (hv j)) hq.le,?_⟩⟩
  rcases (hv j).eq_or_lt with hj | hj
  · rw [hj, sub_self, zero_div]
    exact le_max_left _ _
  obtain ⟨δ,hδ,hd⟩ := inward y t h hv j hj
  have hdir := hp _ hd
  rw [zero_sub,add_sub_cancel_left,inner_neg_left,real_inner_smul_right,
    inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,neg_nonpos] at hdir
  have hi : t j - ⟪v,y j⟫ ≤ t j * (1-‖v‖^2) := by
    linarith only [nonneg_of_mul_nonneg_right hdir hδ]
  have ht := pos_of_mul_pos_left ((sub_pos.mpr hj).trans_le hi) hs.le
  have hsq : 1-‖v‖^2 ≤ Real.sqrt (1-‖v‖^2) := by
    have h₁ := Real.sqrt_le_one.mpr (show 1-‖v‖^2 ≤ 1 by linarith [sq_nonneg ‖v‖])
    nlinarith only [hq, h₁, Real.sq_sqrt hs.le]
  exact ((div_le_iff₀ hq).mpr (hi.trans (mul_le_mul_of_nonneg_left hsq ht.le))).trans
    (le_max_right _ _)

theorem move [FiniteDimensional ℝ E] [Fintype ι]
    (h : ∀ i j, i ≠ j → ⟪y i,y j⟫ < t i * t j)
    (w : E) (hw : ‖w‖ < 1) (hf : ∀ i, ⟪w,y i⟫ ≤ t i) :
    ∃ v : E, ‖v‖ < 1 ∧ ∀ i, 0 ≤ (t i - ⟪v,y i⟫) / Real.sqrt (1-‖v‖^2) ∧
      (t i - ⟪v,y i⟫) / Real.sqrt (1-‖v‖^2) ≤ max 0 (t i) := by
  let := FiniteDimensional.complete ℝ E
  exact move_hilbert y t (fun i j hij => (h i j hij).le) w hw hf

end GS.Time
