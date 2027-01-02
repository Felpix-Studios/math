import SphericalCodes.Constructions.Pair

/-!
# Repetition

Replace each entry by a constant t by t block, dividing the entry by t.
The sum over the copies is the only part visible to the repeated matrix.
-/

noncomputable section
namespace SC.Constructions
open EndStatement Matrix

variable {ι : Type} {t : ℕ} {C D : Matrix ι ι ℝ}

def repeated (t : ℕ) (C : Matrix ι ι ℝ) : Matrix (ι × Fin t) (ι × Fin t) ℝ :=
  .of fun i j ↦ C i.1 j.1 / t

@[simp] lemma repeated_apply (i j : ι × Fin t) : repeated t C i j = C i.1 j.1 / t := rfl

lemma repeated_symm (t : ℕ) (hs : C.IsSymm) : (repeated t C).IsSymm := by
  ext i j
  simp only [transpose_apply, repeated_apply, hs.apply i.1 j.1]

lemma repeated_add (t : ℕ) : repeated t (C + D) = repeated t C + repeated t D := by
  ext i j
  simp [add_div]

variable [Fintype ι]

lemma repeated_row (ht : 0 < t) (hr : ∀ i, ∑ j, C i j = 1) (i : ι × Fin t) :
    ∑ j, repeated t C i j = 1 := by
  simp [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_div, hr, ht.ne']

lemma repeated_mul (ht : 0 < t) :
    repeated t C * repeated t D = repeated t (C * D) := by
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, repeated_apply, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

def collapse (v : ι × Fin t → ℝ) (i : ι) : ℝ := ∑ k, v (i,k)

lemma repeated_dot (C : Matrix ι ι ℝ) (v : ι × Fin t → ℝ) :
    v ⬝ᵥ (repeated t C *ᵥ v) = (collapse v ⬝ᵥ (C *ᵥ collapse v)) / t := by
  have he (i : ι × Fin t) : (repeated t C *ᵥ v) i = (C *ᵥ collapse v) i.1 / t := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, repeated_apply, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum, collapse]
    ring
  simp only [dotProduct, he, Fintype.sum_prod_type, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul, collapse, mul_div_assoc]

lemma collapse_sq (v : ι × Fin t → ℝ) :
    collapse v ⬝ᵥ collapse v ≤ (t : ℝ) * (v ⬝ᵥ v) := by
  rw [dotProduct, dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simpa [collapse, pow_two] using Finset.sum_mul_sq_le_sq_mul_sq
    Finset.univ (fun _ : Fin t ↦ (1:ℝ)) (fun k ↦ v (i,k))

variable [DecidableEq ι]

lemma repeated_pos (p : StochasticPair C D) (ht : 0 < t)
    (v : ι × Fin t → ℝ) (hv : ∑ i, v i = 0) (hne : v ≠ 0) :
    0 < v ⬝ᵥ ((1 - (2 : ℝ) • repeated t C) *ᵥ v) := by
  have hsum : ∑ i, collapse v i = 0 := by
    simpa only [Fintype.sum_prod_type, collapse] using hv
  rw [sub_mulVec, one_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
    smul_eq_mul, repeated_dot]
  by_cases hc : collapse v = 0
  · simpa [hc] using dotProduct_star_self_pos_iff.mpr hne
  · have h := p.hpos (collapse v) hsum hc
    rw [sub_mulVec, one_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul] at h
    rw [sub_pos, ← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm (v ⬝ᵥ v)]
    exact (sub_pos.mp h).trans_le (collapse_sq v)

theorem repeated_pair (ht : 0 < t) (p : StochasticPair C D) :
    StochasticPair (repeated t C) (repeated t D) := by
  refine ⟨repeated_symm t p.hCsym, repeated_symm t p.hDsym, ?_, ?_, ?_, ?_,
    repeated_row ht p.hCrow, repeated_row ht p.hDrow, ?_, ?_, repeated_pos p ht⟩
  · exact fun i j ↦ div_nonneg (p.hCnonneg _ _) (by positivity)
  · exact fun i j ↦ div_nonneg (p.hDnonneg _ _) (by positivity)
  · simp [p.hCdiag]
  · simp [p.hDdiag]
  · rw [repeated_mul ht, ← repeated_add, p.hCD, repeated_add]
  · rw [repeated_mul ht, ← repeated_add, p.hDC, repeated_add]

end SC.Constructions
