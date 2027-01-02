import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Choosing generic rows while preserving strict inequalities

We maintain the interpolation property of all full row rank submatrices.
A row supported on one more column than the number of constraints gives
a nonzero null vector. The new row has only finitely many hyperplanes to
avoid, one for each choice of the old rows and columns.
-/

noncomputable section
namespace GS.Axes
open Finset Filter
open scoped Topology

variable {I X : Type} [Fintype X]

private lemma avoid [Fintype I] (z : I → X → ℝ) (hz : ∀ i, z i ≠ 0)
    (P : (X → ℝ) → Prop) (y : X → ℝ) (hy : ∀ᶠ u in 𝓝 y, P u) :
    ∃ u, P u ∧ ∀ i, z i ⬝ᵥ u ≠ 0 := by
  classical
  have aux (A : Finset I) : ∃ u, (∀ᶠ v in 𝓝 u, P v) ∧ ∀ i ∈ A, z i ⬝ᵥ u ≠ 0 := by
    induction A using Finset.induction_on with
    | empty => exact ⟨y,hy,by simp⟩
    | @insert i A _ ih =>
      obtain ⟨u,hu,ha⟩ := ih
      have hp : ∀ᶠ v in 𝓝 u, ∀ j ∈ A, z j ⬝ᵥ v ≠ 0 := by
        refine (eventually_all_finite A.finite_toSet).mpr fun j hj => ?_
        exact (continuous_const.dotProduct continuous_id).continuousAt.eventually_ne (ha j hj)
      by_cases h : z i ⬝ᵥ u = 0
      · have hlim : Tendsto (fun t : ℝ => u + t • z i) (𝓝[>] 0) (𝓝 u) := by
          have hc : Continuous (fun t : ℝ => u + t • z i) := by fun_prop
          simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        obtain ⟨t,ht,ht',ht''⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
          (hlim.eventually (hu.eventually_nhds.and hp))).exists
        refine ⟨_,ht',fun j hj => ?_⟩
        rcases mem_insert.mp hj with rfl|hj
        · rw [dotProduct_add,h,zero_add,dotProduct_smul,smul_eq_mul]
          exact mul_ne_zero (ne_of_gt (show 0 < t from ht)) (mt dotProduct_self_eq_zero.mp (hz j))
        exact ht'' j hj
      exact ⟨u,hu,by simpa [h] using ha⟩
  obtain ⟨u,hu,ha⟩ := aux univ
  exact ⟨u,hu.self_of_nhds,by simpa using ha⟩

/-- Prescribe dot products with any selected rows, using at least as many columns. -/
def Controls (d : I → X → ℝ) (U : Finset I) : Prop :=
  ∀ A ⊆ U, ∀ B : Finset X, A.card ≤ B.card → ∀ t : I → ℝ,
    ∃ y : X → ℝ, (∀ x ∉ B, y x = 0) ∧ ∀ j ∈ A, y ⬝ᵥ d j = t j

variable {d : I → X → ℝ} {U : Finset I}

lemma controls_empty (D : I → X → ℝ) : Controls D ∅ := by
  intro A hA B _ t
  exact ⟨0,by simp [subset_empty.mp hA]⟩

private lemma Controls.null (h : Controls d U) (A : Finset I) (B : Finset X)
    (ha : A ⊆ U) (hb : A.card < B.card) :
    ∃ z : X → ℝ, z ≠ 0 ∧ (∀ x ∉ B, z x = 0) ∧ ∀ j ∈ A, z ⬝ᵥ d j = 0 := by
  classical
  obtain ⟨x,hx⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hb)
  obtain ⟨v,hv,hv'⟩ := h A ha (B.erase x) (by rw [card_erase_of_mem hx]; omega)
    (fun j => d j x)
  refine ⟨Pi.single x (1:ℝ) - v,?_,?_,?_⟩
  · intro hz
    have hz' := congrFun hz x
    simp [hv x (by simp)] at hz'
  · intro y hy
    have hne : y ≠ x := by rintro rfl; contradiction
    simp [hne,hv y (by simp [hy])]
  · intro i hi
    rw [sub_dotProduct,single_dotProduct,one_mul,hv' i hi,sub_self]

/-- Adjoin one new row in any prescribed neighborhood. -/
lemma Controls.extend [Fintype I] [DecidableEq I] (h : Controls d U) (i : I)
    (P : (X → ℝ) → Prop) (y : X → ℝ) (hy : ∀ᶠ u in 𝓝 y, P u) :
    ∃ u, P u ∧ Controls (Function.update d i u) (insert i U) := by
  classical
  let J := {AB : Finset I × Finset X // AB.1 ⊆ U ∧ AB.1.card < AB.2.card}
  choose z hz hzB hzA using fun q : J => h.null q.val.1 q.val.2 q.property.1 q.property.2
  obtain ⟨u,hu,hu'⟩ := avoid z hz P y hy
  refine ⟨u,hu,?_⟩
  intro A hA B hB t
  have ha : A.erase i ⊆ U := by
    intro j hj
    exact (mem_insert.mp (hA (mem_of_mem_erase hj))).resolve_left (ne_of_mem_erase hj)
  obtain ⟨v,hv,hv'⟩ := h _ ha B (card_erase_le.trans hB) t
  by_cases hia : i ∈ A
  · let q : J := ⟨(A.erase i,B),ha,(card_erase_lt_of_mem hia).trans_le hB⟩
    let c := (t i - v ⬝ᵥ u) / (z q ⬝ᵥ u)
    refine ⟨v + c • z q,?_,?_⟩
    · intro x hx
      simp [hv x hx,hzB q x hx]
    · intro j hj
      rw [add_dotProduct,smul_dotProduct,smul_eq_mul]
      by_cases hji : j = i
      · subst j
        unfold c
        rw [Function.update_self,div_mul_cancel₀ _ (hu' q)]
        ring
      have hj' := mem_erase.mpr ⟨hji,hj⟩
      rw [Function.update_of_ne hji,hv' j hj',hzA q j hj',mul_zero,add_zero]
  · refine ⟨v,hv,fun j hj => ?_⟩
    have hji : j ≠ i := by rintro rfl; contradiction
    rw [Function.update_of_ne hji,hv' j (mem_erase.mpr ⟨hji,hj⟩)]

end GS.Axes
