import Mathlib

/-!
# Centered factors in the stochastic pair equations
-/

noncomputable section
namespace SC.Constructions
open Matrix

variable {ι : Type*} [Fintype ι]

/-- Orthogonal projection onto constant vectors. -/
def avg (ι : Type*) [Fintype ι] : Matrix ι ι ℝ :=
  .of fun _ _ ↦ (Fintype.card ι : ℝ)⁻¹

@[simp] lemma avg_apply (i j : ι) : avg ι i j = (Fintype.card ι : ℝ)⁻¹ := rfl

lemma avg_row (i : ι) : ∑ j, avg ι i j = 1 := by
  let : Nonempty ι := ⟨i⟩
  simp [Fintype.card_ne_zero]

lemma avg_symm : (avg ι).IsSymm := rfl

lemma mul_avg_of_row {A : Matrix ι ι ℝ} (h : ∀ i, ∑ j, A i j = 1) : A * avg ι = avg ι := by
  ext i j
  simp only [Matrix.mul_apply, avg_apply, ← Finset.sum_mul, h, one_mul]

lemma avg_mul_of_row {A : Matrix ι ι ℝ} (hs : A.IsSymm) (h : ∀ i, ∑ j, A i j = 1) :
    avg ι * A = avg ι := by
  have he := congrArg Matrix.transpose (mul_avg_of_row h)
  rwa [transpose_mul, avg_symm.eq, hs.eq] at he

lemma mul_avg_of_centered {A : Matrix ι ι ℝ} (h : ∀ i, ∑ j, A i j = 0) :
    A * avg ι = 0 := by
  ext i j
  simp only [Matrix.mul_apply, avg_apply, ← Finset.sum_mul, h, zero_mul, Matrix.zero_apply]

variable [DecidableEq ι]

/-- Orthogonal projection onto the subspace of vectors summing to zero. -/
def proj (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℝ := 1 - avg ι

/-- Unscaled Gram matrix on one side of the matching. -/
def side (C : Matrix ι ι ℝ) : Matrix ι ι ℝ := 1 - (2 : ℝ) • C + avg ι

variable {C D : Matrix ι ι ℝ}

lemma proj_symm : (proj ι).IsSymm := (isSymm_one).sub avg_symm

lemma side_symm (h : C.IsSymm) : (side C).IsSymm :=
  (isSymm_one.sub (h.smul 2)).add avg_symm

lemma side_row (hrow : ∀ i, ∑ j, C i j = 1) (i : ι) : ∑ j, side C i j = 0 := by
  simp only [side, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, avg_row, hrow]
  norm_num [Matrix.one_apply]

lemma mul_proj_of_centered (h : ∀ i, ∑ j, C i j = 0) : C * proj ι = C := by
  rw [proj, mul_sub, mul_one, mul_avg_of_centered h, sub_zero]

lemma proj_mul_of_centered (hs : C.IsSymm) (h : ∀ i, ∑ j, C i j = 0) : proj ι * C = C := by
  have he := congrArg Matrix.transpose (mul_proj_of_centered h)
  rwa [transpose_mul, proj_symm.eq, hs.eq] at he

lemma proj_mulVec_sum (x : ι → ℝ) : ∑ i, (proj ι *ᵥ x) i = 0 := by
  by_cases h : Nonempty ι
  · rw [proj, sub_mulVec, one_mulVec]
    simp [mulVec, dotProduct, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Fintype.card_ne_zero]
  · have := not_nonempty_iff.mp h
    simp

lemma inverse_factor (h : C * D + C * D = C + D) :
    (1 - (2 : ℝ) • C) * (1 - (2 : ℝ) • D) = 1 := by
  simp only [two_smul]
  noncomm_ring [h]

lemma side_mul (hC : ∀ i, ∑ j, C i j = 1) (hD : ∀ i, ∑ j, D i j = 1)
    (hsD : D.IsSymm) (h : C * D + C * D = C + D) :
    side C * side D = proj ι := by
  unfold side proj
  rw [add_mul, mul_add, inverse_factor h, mul_add, mul_avg_of_row avg_row,
    sub_mul, one_mul, Matrix.smul_mul, mul_avg_of_row hC, mul_sub, mul_one,
    Matrix.mul_smul, avg_mul_of_row hsD hD]
  simp only [two_smul]
  abel

lemma side_posSemidef (hs : C.IsSymm) (hr : ∀ i, ∑ j, C i j = 1)
    (hp : ∀ v : ι → ℝ, (∑ i, v i) = 0 → v ≠ 0 → 0 < v ⬝ᵥ ((1 - (2:ℝ) • C) *ᵥ v)) :
    (side C).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr (side_symm hs))
  intro x
  have he : (proj ι)ᴴ * (1 - (2:ℝ) • C) * proj ι = side C := by
    rw [conjTranspose_eq_transpose_of_trivial, proj_symm.eq, mul_assoc]
    have he' : (1 - (2:ℝ) • C) * proj ι = side C := by
      rw [proj, mul_sub, mul_one, sub_mul, one_mul, Matrix.smul_mul, mul_avg_of_row hr, side]
      simp only [two_smul]
      abel
    rw [he', proj_mul_of_centered (side_symm hs) (side_row hr)]
  rw [← he, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, star_trivial]
  by_cases hz : proj ι *ᵥ x = 0
  · simp [hz]
  · exact (hp _ (proj_mulVec_sum x) hz).le

end SC.Constructions
