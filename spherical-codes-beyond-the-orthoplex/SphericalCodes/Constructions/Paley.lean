import SphericalCodes.Constructions.Character
import SphericalCodes.Constructions.Pair

/-!
# The Paley pair

Write J for the all-ones matrix, E for the symmetric character matrix.
The two unnormalized factors are J - I + E and J - I - E.
On vectors summing to zero the required positive quadratic form,
multiplied by q - 1, is the squared norm of E v - v.
-/

noncomputable section
namespace SC.Constructions
open EndStatement Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def paley (E : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ((Fintype.card ι : ℝ) - 1)⁻¹ • (ones ι - 1 + E)

omit [Fintype ι] [DecidableEq ι] in
lemma ones_symm : (ones ι).IsSymm := rfl

lemma paley_symm {E : Matrix ι ι ℝ} (h : E.IsSymm) : (paley E).IsSymm :=
  ((ones_symm.sub isSymm_one).add h).smul _

lemma paley_entries {E : Matrix ι ι ℝ} (hdiag : ∀ i, E i i = 0)
    (hsign : ∀ i j, i ≠ j → E i j = 1 ∨ E i j = -1) (i j : ι) :
    paley E i j = 0 ∨ paley E i j = 2 / ((Fintype.card ι : ℝ) - 1) := by
  simp only [paley, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.sub_apply, ones_apply, Matrix.one_apply]
  by_cases hij : i = j
  · simp [hij, hdiag]
  · rcases hsign i j hij with h | h <;> norm_num [hij, h, div_eq_mul_inv, mul_comm]

lemma paley_diag {E : Matrix ι ι ℝ} (hdiag : ∀ i, E i i = 0) (i : ι) : paley E i i = 0 := by
  simp [paley, hdiag]

lemma paley_nonneg [Nontrivial ι] {E : Matrix ι ι ℝ} (hdiag : ∀ i, E i i = 0)
    (hsign : ∀ i j, i ≠ j → E i j = 1 ∨ E i j = -1) (i j : ι) : 0 ≤ paley E i j := by
  have h : 1 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.one_lt_card
  rcases paley_entries hdiag hsign i j with he | he <;> rw [he]
  positivity

lemma paley_row [Nontrivial ι] {E : Matrix ι ι ℝ} (hr : ∀ i, ∑ j, E i j = 0)
    (i : ι) : ∑ j, paley E i j = 1 := by
  have h : 1 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.one_lt_card
  simp [paley, Matrix.one_apply, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, hr, (sub_pos.mpr h).ne']

omit [DecidableEq ι] in
lemma ones_mul_ones : ones ι * ones ι = (Fintype.card ι : ℝ) • ones ι := by
  ext i j
  simp [Matrix.mul_apply]

omit [DecidableEq ι] in
lemma mul_ones_zero {E : Matrix ι ι ℝ} (hr : ∀ i, ∑ j, E i j = 0) : E * ones ι = 0 := by
  ext i j
  simp [Matrix.mul_apply, hr]

lemma paley_product [Nontrivial ι] {E : Matrix ι ι ℝ} (hs : E.IsSymm)
    (hr : ∀ i, ∑ j, E i j = 0)
    (he : E * E = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ) - ones ι) :
    paley E * paley (-E) + paley E * paley (-E) = paley E + paley (-E) := by
  let q : ℝ := Fintype.card ι
  have h : 1 < q := by unfold q; exact_mod_cast Fintype.one_lt_card
  have he₀ := mul_ones_zero hr
  have he₁ : ones ι * E = 0 := by
    have ht := congrArg Matrix.transpose he₀
    rwa [transpose_mul, ones_symm.eq, hs.eq, transpose_zero] at ht
  have he₂ : (ones ι - 1 + E) * (ones ι - 1 + -E) = (q - 1) • (ones ι - 1) := by
    simp only [add_mul, mul_add, mul_neg, sub_mul, mul_sub, one_mul, mul_one,
      he₀, he₁, he, ones_mul_ones, q, smul_sub, sub_smul, one_smul]
    abel
  unfold paley
  rw [Matrix.smul_mul, Matrix.mul_smul, he₂, smul_smul _ (q - 1), inv_mul_cancel₀ (sub_pos.mpr h).ne',
    one_smul, ← smul_add, ← smul_add]
  congr 1
  abel

omit [DecidableEq ι] in
lemma ones_mulVec_zero {v : ι → ℝ} (hv : ∑ i, v i = 0) : ones ι *ᵥ v = 0 := by
  ext i
  simp [mulVec, dotProduct, hv]

lemma paley_pos [Nontrivial ι] {E : Matrix ι ι ℝ} (hs : E.IsSymm)
    (he : E * E = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ) - ones ι)
    (v : ι → ℝ) (hv : ∑ i, v i = 0) (hne : v ≠ 0) :
    0 < v ⬝ᵥ ((1 - (2 : ℝ) • paley E) *ᵥ v) := by
  let q : ℝ := Fintype.card ι
  have h : 1 < q := by unfold q; exact_mod_cast Fintype.one_lt_card
  have hev : E *ᵥ E *ᵥ v = q • v := by
    rw [mulVec_mulVec, he, sub_mulVec, smul_mulVec, one_mulVec, ones_mulVec_zero hv, sub_zero]
  have hne' : E *ᵥ v - v ≠ 0 := by
    intro hzero
    have hv' := sub_eq_zero.mp hzero
    rw [hv', hv'] at hev
    exact (smul_ne_zero (sub_pos.mpr h).ne' hne) (by rw [sub_smul, one_smul, ← hev, sub_self])
  have hpos : 0 < (E *ᵥ v - v) ⬝ᵥ (E *ᵥ v - v) := by
    simpa only [star_trivial] using dotProduct_star_self_pos_iff.mpr hne'
  have hed : (E *ᵥ v) ⬝ᵥ (E *ᵥ v) = q * (v ⬝ᵥ v) := by
    nth_rw 1 [← vecMul_transpose E v]
    rw [hs.eq, ← dotProduct_mulVec, hev, dotProduct_smul, smul_eq_mul]
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hed, dotProduct_comm (E *ᵥ v) v] at hpos
  rw [paley, sub_mulVec, one_mulVec, smul_mulVec, smul_mulVec, add_mulVec, sub_mulVec,
    ones_mulVec_zero hv, one_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    dotProduct_add, dotProduct_sub, dotProduct_zero, smul_eq_mul, smul_eq_mul]
  apply (mul_pos_iff_of_pos_left (sub_pos.mpr h)).mp
  refine lt_of_lt_of_eq hpos ?_
  have hne₀ := (sub_pos.mpr h).ne'
  unfold q at *
  field_simp
  ring

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem paley_pair (h : Fintype.card F % 4 = 1) :
    StochasticPair (paley (charMatrix F)) (paley (-charMatrix F)) := by
  have hodd : ringChar F ≠ 2 := fun he ↦ by
    have := FiniteField.even_card_of_char_two he
    omega
  have hs := char_symm h
  have he := char_mul_transpose hodd
  rw [hs.eq] at he
  have hd (i : F) : (-charMatrix F) i i = 0 := by simp
  have hr (i : F) : ∑ j, (-charMatrix F) i j = 0 := by
    simp [Finset.sum_neg_distrib, char_row hodd]
  have hsign (i j : F) (hij : i ≠ j) :
      (-charMatrix F) i j = 1 ∨ (-charMatrix F) i j = -1 := by
    rcases char_sign hij with h | h <;> simp [h]
  have hprod := paley_product hs (char_row hodd) he
  refine ⟨paley_symm hs, paley_symm hs.neg, paley_nonneg char_diag (fun _ _ ↦ char_sign),
    paley_nonneg hd hsign, paley_diag char_diag, paley_diag hd, paley_row (char_row hodd),
    paley_row hr, hprod, ?_, paley_pos hs he⟩
  have ht := congrArg Matrix.transpose hprod
  rwa [transpose_add, transpose_add, transpose_mul, (paley_symm hs).eq, (paley_symm hs.neg).eq] at ht

end SC.Constructions
