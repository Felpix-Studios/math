import SphericalCodes.Constructions.Balanced
import SphericalCodes.Constructions.Pair
import SphericalCodes.Core.Minimum

/-!
# Realizing a reciprocal circulant code
-/

noncomputable section
namespace SC.Constructions
open EndStatement
open scoped RealInnerProductSpace

variable {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G] {R : ℝ}
variable {e h f g : G → ℝ} {d : ℕ}

def block (R : ℝ) (f : G → ℝ) := proj G + (R^2)⁻¹ • Matrix.circulant f

lemma block_apply (s : Scale G R) (f : G → ℝ) (i j : G) :
    block R f i j = (if i = j then 1 else 0) - (R^2)⁻¹ + (R^2)⁻¹ * f (i-j) := by
  simp [block, proj, Matrix.one_apply, s.card]

lemma block_symm (R : ℝ) (hf : sym f) : (block R f).IsSymm :=
  proj_symm.add ((Matrix.circulant_isSymm_iff.mpr hf).smul _)

omit [AddCommGroup G] in
lemma proj_row (i : G) : ∑ j, proj G i j = 0 := by
  simp only [proj, Matrix.sub_apply, Finset.sum_sub_distrib, avg_row]
  simp [Matrix.one_apply]

omit [DecidableEq G] in
lemma circ_row (hf : ∑ i, f i = 0) (i : G) : ∑ j, Matrix.circulant f i j = 0 :=
  ((Equiv.subLeft i).sum_comp f).trans hf

omit [DecidableEq G] in
lemma correction_row (R : ℝ) (hf : ∑ i, f i = 0) (i : G) :
    ∑ j, ((R^2)⁻¹ • Matrix.circulant f) i j = 0 := by
  simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, circ_row hf, mul_zero]

lemma block_row (R : ℝ) (hf : ∑ i, f i = 0) (i : G) :
    ∑ j, block R f i j = 0 := by
  simp only [block, Matrix.add_apply, Finset.sum_add_distrib, proj_row, correction_row R hf, add_zero]

lemma block_product (s : Scale G R) (h₁ : ∑ i, f i = 0)
    (hg : sym g) (h₂ : ∑ i, g i = 0)
    (hfg : f ⋆ᵣ g = -(R^2) • (f+g)) :
    block R f * block R g = proj G := by
  have hp := s.pos
  have hg' := (Matrix.circulant_isSymm_iff.mpr hg).smul ((R^2)⁻¹)
  rw [block, block, add_mul, mul_add, mul_add, mul_proj_of_centered proj_row,
    mul_proj_of_centered (correction_row _ h₁), proj_mul_of_centered hg' (correction_row _ h₂),
    Matrix.smul_mul, Matrix.mul_smul, Matrix.circulant_mul]
  change proj G + _ + (_ + (R^2)⁻¹ • (R^2)⁻¹ • Matrix.circulant (f ⋆ᵣ g)) = proj G
  rw [hfg, Matrix.circulant_smul, neg_smul, smul_neg, inv_smul_smul₀ (by positivity : R^2 ≠ 0),
    smul_neg, Matrix.circulant_add, smul_add]
  abel

lemma block_psd (s : Scale G R) (hf : sym f) (h₁ : ∑ i, f i = 0)
    (hop : ∀ x, len (f ⋆ᵣ x) ≤ R^2 * len x) : (block R f).PosSemidef := by
  let A := (R^2)⁻¹ • Matrix.circulant f
  have ha : A.IsSymm := (Matrix.circulant_isSymm_iff.mpr hf).smul _
  have hp := s.pos
  have ht : (1 + A).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.add ha)) ?_
    intro x
    rw [star_trivial, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, ← len_sq_dot]
    unfold A
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    change 0 ≤ len x ^ 2 + (R^2)⁻¹ * (x ⬝ᵥ (f ⋆ᵣ x))
    have he := (abs_dot x (f ⋆ᵣ x)).trans (mul_le_mul_of_nonneg_left (hop x) (len_nn x))
    field_simp
    linarith only [(abs_le.mp he).1]
  have H := ht.conjTranspose_mul_mul_same (proj G)
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, proj_symm.eq, mul_add, mul_one,
    proj_mul_of_centered ha (correction_row R h₁), add_mul, mul_proj_of_centered proj_row,
    mul_proj_of_centered (show ∀ i, ∑ j, A i j = 0 from correction_row R h₁)] at H

lemma fixed_block_realization (s : Scale G R) (p : SignRow R e) (F : Fixed R e h)
    (hcard : Fintype.card G = d+1) :
    ∃ X Y : G → Space d,
      (∀ i j, ⟪X i, X j⟫ = (R^2 / (R^2 - 1 + h 0)) * block R (h - col R e h) i j) ∧
      (∀ i j, ⟪X i, Y j⟫ = -((R^2 / (R^2 - 1 + h 0)) * proj G i j)) ∧
      (∀ i j, ⟪Y i, Y j⟫ = (R^2 / (R^2 - 1 + h 0)) * block R (h + col R e h) i j) := by
  let v := col R e h
  have hv : sym v := col_sym p F.even
  have ht : ∑ i, v i = 0 := s.center_total _
  have h₁ : ∑ i, (h-v) i = 0 := by simp [Finset.sum_sub_distrib, ht, F.total s]
  have h₂ : ∑ i, (h+v) i = 0 := by simp [Finset.sum_add_distrib, ht, F.total s]
  have he : (h-v) ⋆ᵣ (h+v) = -(R^2) • ((h-v)+(h+v)) := by
    rw [sub_cv, cv_add, cv_add, cv_comm v h, show (h-v)+(h+v) = h+h by abel,
      ← two_smul ℝ h, smul_smul, show -(R^2) * 2 = -(2*R^2) by ring, neg_smul, F.eqn]
    unfold v
    abel
  have hop (x : G → ℝ) : len ((h-v) ⋆ᵣ x) ≤ R^2 * len x := by
    rw [sub_cv]
    apply (len_sub _ _).trans
    unfold v
    linarith only [col_operator p s F.small x, ball_operator s F.small x,
      mul_nonneg (sq_nonneg R) (len_nn x)]
  have hn : 0 < R^2 - 1 + h 0 := by linarith only [s.sq_large, F.diag_nonneg p s]
  exact realize_reciprocal hcard (block_psd s (F.even.sub hv) h₁ hop) (block_row R h₁)
    (block_symm R (F.even.add hv))
    (block_product s h₁ (F.even.add hv) h₂ he)
    (mul_proj_of_centered (block_row R h₂)) (div_nonneg (sq_nonneg _) hn.le)

theorem fixed_feasible (s : Scale G R) (p : SignRow R e) (F : Fixed R e h)
    (hr : |rowError R e h| ≤ 10^44/R) (hcard : Fintype.card G = d+1) :
    Feasible d (2*d+2) (1 / (R^2 - 1 + h 0)) := by
  obtain ⟨X, Y, hx, hxy, hy⟩ := fixed_block_realization s p F hcard
  have hn : 0 < R^2 - 1 + h 0 := by linarith only [s.sq_large, F.diag_nonneg p s]
  have hp := s.pos
  let a := R^2 / (R^2 - 1 + h 0)
  have hu (f : G → ℝ) (hf : f 0 = h 0) (i : G) : a * block R f i i = 1 := by
    unfold a
    rw [block_apply s, if_pos rfl, sub_self, hf]
    field_simp
  have hb (f : G → ℝ) (hf : ∀ i, i ≠ 0 → f i ≤ 2) (i j : G) (hij : i ≠ j) :
      a * block R f i j ≤ 1 / (R^2 - 1 + h 0) := by
    unfold a
    rw [block_apply s, if_neg hij]
    field_simp
    linarith only [hf _ (sub_ne_zero.mpr hij)]
  have hc (i j : G) : ⟪X i, Y j⟫ ≤ 1 / (R^2 - 1 + h 0) := by
    rw [hxy, proj, Matrix.sub_apply, Matrix.one_apply, avg_apply, s.card]
    split <;> field_simp <;> linarith [sq_nonneg R]
  have hcode : Code (Sum.elim X Y) (1 / (R^2 - 1 + h 0)) := by
    constructor
    · rintro (i | i)
      · rw [Sum.elim_inl, hx]
        exact hu _ (by simp [col_zero p]) i
      · rw [Sum.elim_inr, hy]
        exact hu _ (by simp [col_zero p]) i
    · rintro (i | i) (j | j) hij
      · rw [Sum.elim_inl, Sum.elim_inl, hx]
        exact hb _ (fun k hk ↦ by
          rw [Pi.sub_apply]
          linarith only [F.cap p s hr k hk, neg_le_abs (col R e h k)]) i j (by simpa using hij)
      · exact hc i j
      · rw [real_inner_comm]
        exact hc j i
      · rw [Sum.elim_inr, Sum.elim_inr, hy]
        exact hb _ (fun k hk ↦ by
          rw [Pi.add_apply]
          linarith only [F.cap p s hr k hk, le_abs_self (col R e h k)]) i j (by simpa using hij)
  let α : Fin (2*d+2) ≃ G ⊕ G := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum, hcard]; omega)).symm
  exact ⟨_, code_comp hcode α.injective⟩

end SC.Constructions
