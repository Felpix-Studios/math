import Mathlib

/-!
# A weighted cut

A minimal monochromatic weight leaves each vertex with at most half
of its incident weight inside its own class. Keep the required number
of vertices of the larger class.
-/

noncomputable section
namespace SC.Cut
open Finset
variable {ι : Type} [Fintype ι]

private def score (w : ι → ι → ℝ) (f : ι → Bool) :=
  ∑ i, ∑ j, if f i = f j then w i j else 0

private theorem flip (w : ι → ι → ℝ) (hw : ∀ i j, w i j = w j i) (hd : ∀ i, w i i = 0)
    (f : ι → Bool) (hf : ∀ g, score w f ≤ score w g) (k : ι) :
    2 * (∑ j, if f k = f j then w k j else 0) ≤ ∑ j, w k j := by
  classical
  let g := fun i => if i = k then !(f i) else f i
  let Δ := fun j => w k j - 2 * (if f k = f j then w k j else 0)
  have h (i j : ι) :
      (if g i = g j then w i j else 0) =
      (if f i = f j then w i j else 0) +
        ((if k = i then Δ j else 0) + (if k = j then Δ i else 0)) := by
    by_cases hi : k = i
    · subst i
      by_cases hj : k = j
      · subst j; simp [hd, Δ]
      · simp only [g, Δ, if_neg (Ne.symm hj), if_neg hj, ↓reduceIte]
        cases f k <;> cases f j <;> norm_num <;> ring
    · by_cases hj : k = j
      · subst j
        rw [hw i k]
        simp only [g, Δ, if_neg (Ne.symm hi), if_neg hi, ↓reduceIte]
        cases f k <;> cases f i <;> norm_num <;> ring
      · simp [g, hi, (Ne.symm hi), hj, (Ne.symm hj)]
  have hg := hf g
  unfold score at hg
  simp_rw [h, sum_add_distrib] at hg
  have eq : ∑ i, ∑ j, (if k = i then Δ j else 0) = ∑ j, Δ j := by
    rw [sum_comm]; simp
  rw [eq] at hg
  simp only [Fintype.sum_ite_eq, Δ, sum_sub_distrib, ← mul_sum] at hg
  linarith

theorem select {l : ℕ} (hl : l ≤ (Fintype.card ι + 1) / 2)
    (w : ι → ι → ℝ) (hw : ∀ i j, w i j = w j i)
    (hd : ∀ i, w i i = 0) (hn : ∀ i j, 0 ≤ w i j) :
    ∃ e : Fin l ↪ ι, ∀ i, 2 * ∑ j, w (e i) (e j) ≤ ∑ j, w (e i) j := by
  classical
  obtain ⟨f, _, hf⟩ := univ.exists_min_image (score w) univ_nonempty
  have big : ∃ a, l ≤ Fintype.card {i : ι // f i = a} := by
    by_cases h : l ≤ Fintype.card {i : ι // f i = true}
    · exact ⟨true, h⟩
    refine ⟨false, ?_⟩
    have hc := Fintype.card_subtype_compl (fun i => f i = true)
    simp only [Bool.not_eq_true] at hc
    omega
  obtain ⟨a,ha⟩ := big
  obtain ⟨u⟩ : Nonempty (Fin l ↪ {i : ι // f i = a}) :=
    Function.Embedding.nonempty_of_card_le (by simpa using ha)
  let e := u.trans (Function.Embedding.subtype _)
  have he (i : Fin l) : f (e i) = a := (u i).property
  refine ⟨e, fun i => le_trans ?_ (flip w hw hd f (fun g => hf g (mem_univ g)) (e i))⟩
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  let g := fun j => if f (e i) = f j then w (e i) j else 0
  calc
    _ = ∑ j ∈ univ.map e, g j := by simp [sum_map, g, he]
    _ ≤ ∑ j, g j := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ =>
      by unfold g; split <;> simp [hn]
end SC.Cut
