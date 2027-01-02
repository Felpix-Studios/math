import Mathlib

/-!
# A weighted cut

A minimal monochromatic weight leaves each vertex with at most half
of its incident weight inside its own class. Keep the required number
of vertices of the larger class.
-/

noncomputable section
namespace GS.Midpoint.Partition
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

theorem halve (w : ι → ι → ℝ) (hw : ∀ i j, w i j = w j i) (hd : ∀ i, w i i = 0) :
    ∃ f : ι → Bool, ∀ b : Bool, ∀ i : {i // f i = b},
      2 * (∑ j : {j // f j = b}, w i j) ≤ ∑ j, w i j := by
  classical
  obtain ⟨f, _, hf⟩ := univ.exists_min_image (score w) univ_nonempty
  refine ⟨f,fun b i => ?_⟩
  have h := flip w hw hd f (fun g => hf g (mem_univ g)) i
  rw [i.property] at h
  simpa only [eq_comm (a := b),← sum_filter, sum_subtype (p := fun j => f j = b)
    (filter (fun j => f j = b) univ) (fun j => by simp)] using h

theorem larger {l : ℕ} (hl : l ≤ (Fintype.card ι + 1) / 2) (f : ι → Bool) :
    ∃ b : Bool, Nonempty (Fin l ↪ {i // f i = b}) := by
  have big : ∃ a, l ≤ Fintype.card {i : ι // f i = a} := by
    by_cases h : l ≤ Fintype.card {i : ι // f i = true}
    · exact ⟨true, h⟩
    refine ⟨false, ?_⟩
    have hc := Fintype.card_subtype_compl (fun i => f i = true)
    simp only [Bool.not_eq_true] at hc
    omega
  obtain ⟨a,ha⟩ := big
  exact ⟨a,Function.Embedding.nonempty_of_card_le (by simpa using ha)⟩

end GS.Midpoint.Partition
