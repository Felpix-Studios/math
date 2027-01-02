import Mathlib

/-!
# The quadratic character matrix

For distinct i, j, reindex the field by k ↦ 1 + (i-j)/(j-k).
At k ≠ j this is the quotient of the two factors of the character
correlation. At k = j its value is one, giving a correction of one.
-/

noncomputable section
namespace SC.Constructions
open Matrix

def ones (ι : Type*) : Matrix ι ι ℝ := .of fun _ _ ↦ 1

@[simp] theorem ones_apply {ι : Type*} (i j : ι) : ones ι i j = 1 := rfl

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def charMatrix (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Matrix F F ℝ :=
  .of fun i j ↦ (quadraticChar F (i-j) : ℝ)

@[simp] theorem char_diag (i : F) : charMatrix F i i = 0 := by
  simp [charMatrix]

theorem char_sign {i j : F} (h : i ≠ j) : charMatrix F i j = 1 ∨ charMatrix F i j = -1 := by
  simp only [charMatrix, of_apply]
  exact_mod_cast quadraticChar_dichotomy (sub_ne_zero.mpr h)

theorem char_row (h : ringChar F ≠ 2) (i : F) : ∑ j, charMatrix F i j = 0 := by
  have he : ∑ j : F, quadraticChar F (i-j) = 0 :=
    ((Equiv.subLeft i).sum_comp (quadraticChar F)).trans (quadraticChar_sum_zero h)
  simp only [charMatrix, of_apply]
  exact_mod_cast he

theorem char_transpose (h : ringChar F ≠ 2) :
    (charMatrix F)ᵀ = ((-1:ℝ) ^ (Fintype.card F / 2)) • charMatrix F := by
  ext i j
  simp only [charMatrix, transpose_apply, of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [show j - i = -1 * (i-j) by ring, map_mul, quadraticChar_neg_one h,
    ZMod.χ₄_eq_neg_one_pow (FiniteField.odd_card_of_char_ne_two h)]
  push_cast
  rfl

theorem char_symm (h : Fintype.card F % 4 = 1) : (charMatrix F).IsSymm := by
  have hodd : ringChar F ≠ 2 := fun he ↦ by
    have := FiniteField.even_card_of_char_two he
    omega
  have heven : Even (Fintype.card F / 2) := ⟨Fintype.card F / 4, by omega⟩
  rw [IsSymm, char_transpose hodd, heven.neg_one_pow, one_smul]

private theorem char_dot_ne (h : ringChar F ≠ 2) {i j : F} (hij : i ≠ j) :
    ∑ k, charMatrix F i k * charMatrix F j k = -1 := by
  let e := (((Equiv.subLeft j).trans (Equiv.inv F)).trans
    (Equiv.mulLeft₀ (i - j) (sub_ne_zero.mpr hij))).trans (Equiv.addLeft 1)
  have he (k : F) : quadraticChar F (e k) =
      quadraticChar F (i-k) * quadraticChar F (j-k) + (if k = j then 1 else 0) := by
    change quadraticChar F (1 + (i-j) * (j-k)⁻¹) = _
    by_cases hk : k = j
    · simp [hk]
    · have hn : j - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
      have ha : 1 + (i-j) * (j-k)⁻¹ = ((i-k) * (j-k)) * ((j-k)⁻¹)^2 := by
        field_simp
        ring
      rw [ha, map_mul, map_mul, quadraticChar_sq_one' (inv_ne_zero hn),
        if_neg hk, add_zero, mul_one]
  have hsum := (e.sum_comp (quadraticChar F)).trans (quadraticChar_sum_zero h)
  simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hsum
  simp only [charMatrix, of_apply]
  exact_mod_cast (show ∑ k, quadraticChar F (i-k) * quadraticChar F (j-k) = -1 by omega)

private theorem char_dot_self (i : F) :
    ∑ k, charMatrix F i k * charMatrix F i k = (Fintype.card F : ℝ) - 1 := by
  calc
    _ = ∑ k : F, (1 - if k = i then 1 else 0 : ℝ) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k = i
      · simp [hk]
      · rcases char_sign (Ne.symm hk) with he | he <;> norm_num [hk, he]
    _ = _ := by simp [Finset.sum_sub_distrib]

theorem char_mul_transpose (h : ringChar F ≠ 2) :
    charMatrix F * (charMatrix F)ᵀ = (Fintype.card F : ℝ) • (1 : Matrix F F ℝ) - ones F := by
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply, ones_apply]
  by_cases hij : i = j
  · simpa [hij] using char_dot_self j
  · simpa [hij] using char_dot_ne h hij

end SC.Constructions
