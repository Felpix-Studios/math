import EndStatement
import SphericalCodes.Constructions.Centered
import SphericalCodes.Constructions.Realize

/-!
# The converse direction of the equality classification

The product equation makes the two centered factors reciprocal.
The unmatched cross entries attain the ceiling.
-/

noncomputable section
namespace SC.Constructions
open EndStatement Matrix
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} {C D : Matrix ι ι ℝ}

theorem pair_gram (hcard : Fintype.card ι = d + 1) (p : StochasticPair C D) :
    ∃ X Y : ι → Space d, EqualityGram X Y C D := by
  have hX := side_posSemidef p.hCsym p.hCrow p.hpos
  have hXY := side_mul p.hCrow p.hDrow p.hDsym p.hCD
  have hYP := mul_proj_of_centered (side_row p.hDrow)
  let m : ℝ := Fintype.card ι
  obtain ⟨X, Y, hXX, hXY', hYY⟩ :=
    realize_reciprocal hcard hX (side_row p.hCrow) (side_symm p.hDsym) hXY hYP
      (show 0 ≤ m / (m + 1) by unfold m; positivity)
  refine ⟨X, Y, ?_⟩
  unfold EqualityGram
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> intro i j <;>
    simp only [hXX, hYY, hXY', side, proj, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, avg_apply, Matrix.one_apply, m, one_div] <;> ring

lemma pair_nontrivial [Nonempty ι] (p : StochasticPair C D) : Nontrivial ι := by
  obtain ⟨i⟩ : Nonempty ι := inferInstance
  by_contra! h
  have hz : ∀ j, C i j = 0 := fun j ↦ by rw [Subsingleton.elim j i, p.hCdiag]
  simpa [hz] using p.hCrow i

lemma pair_code {X Y : ι → Space d} (hcard : Fintype.card ι = d + 1)
    (p : StochasticPair C D) (g : EqualityGram X Y C D) :
    Code (Sum.elim X Y) (1 / ((d : ℝ) + 2)) ∧
    ∃ i j : ι, i ≠ j ∧ ⟪X i, Y j⟫ = 1 / ((d : ℝ) + 2) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by rw [hcard]; omega)
  have := pair_nontrivial p
  let m : ℝ := Fintype.card ι
  have hm : m = (d : ℝ) + 1 := by simp [m, hcard]
  have hp : 0 < m := by rw [hm]; positivity
  have hn : 0 ≤ m / (m + 1) := by positivity
  have he : m / (m + 1) * (1 / m) = 1 / ((d : ℝ) + 2) := by
    rw [hm]
    field_simp
    ring
  have hu : m / (m + 1) * (1 + 1 / m) = 1 := by field_simp
  obtain ⟨hX, hY, hXY⟩ := g
  have hx (i j : ι) : ⟪X i, Y j⟫ ≤ 1 / ((d : ℝ) + 2) := by
    rw [hXY, ← he]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (by split <;> norm_num)) hn
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro (i | i)
    · simpa only [Sum.elim_inl, hX, if_true, p.hCdiag, mul_zero, sub_zero] using hu
    · simpa only [Sum.elim_inr, hY, if_true, p.hDdiag, mul_zero, sub_zero] using hu
  · rintro (i | i) (j | j) hij
    · have h : i ≠ j := fun h ↦ hij (by rw [h])
      simp only [Sum.elim_inl, hX, if_neg h, zero_add]
      rw [← he]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg (by norm_num) (p.hCnonneg i j))) hn
    · exact hx i j
    · rw [real_inner_comm]
      exact hx j i
    · have h : i ≠ j := fun h ↦ hij (by rw [h])
      simp only [Sum.elim_inr, hY, if_neg h, zero_add]
      rw [← he]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg (by norm_num) (p.hDnonneg i j))) hn
  · obtain ⟨i, j, hij⟩ := exists_pair_ne ι
    exact ⟨i, j, hij, by rw [hXY, if_neg hij, sub_zero]; exact he⟩

/-- Theorem 3.1, converse, with equality witnessed on an unmatched label pair. -/
theorem pair_realization (hcard : Fintype.card ι = d + 1) (p : StochasticPair C D) :
    ∃ X Y : ι → Space d, EqualityGram X Y C D ∧
      Code (Sum.elim X Y) (1 / ((d : ℝ) + 2)) ∧
      ∃ i j : ι, i ≠ j ∧ ⟪X i, Y j⟫ = 1 / ((d : ℝ) + 2) := by
  obtain ⟨X, Y, h⟩ := pair_gram hcard p
  exact ⟨X, Y, h, pair_code hcard p h⟩

theorem pair_feasible (hcard : Fintype.card ι = d + 1) (p : StochasticPair C D) :
    Feasible d (2*d+2) (1 / ((d : ℝ) + 2)) := by
  obtain ⟨X, Y, _, h, _⟩ := pair_realization hcard p
  let e : Fin (2*d+2) ≃ ι ⊕ ι := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum, hcard]; omega)).symm
  exact ⟨(Sum.elim X Y) ∘ e, (fun i ↦ h.1 _), fun i j hij ↦ h.2 _ _ (e.injective.ne hij)⟩

end SC.Constructions
