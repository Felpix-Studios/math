import Mathlib

/-! # The nonnegative shift

The estimates hold on arbitrary principal blocks, without the rank bound.
We state the operator inequalities in terms of real quadratic forms.
-/

noncomputable section
namespace SC.Spectral
open Matrix Finset

variable {ι : Type*} [Fintype ι]

theorem sum_sq_bound (x : ι → ℝ) :
    (∑ i, x i) ^ 2 ≤ Fintype.card ι * (x ⬝ᵥ x) := by
  simpa [dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1 : ℝ)) x

theorem dot_self_nn (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x :=
  sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem abs_dot_mulVec_le (Q : Matrix ι ι ℝ) (hQ : ∀ i j, 0 ≤ Q i j) (x : ι → ℝ) :
    |x ⬝ᵥ (Q *ᵥ x)| ≤ (fun i => |x i|) ⬝ᵥ (Q *ᵥ fun i => |x i|) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
  simp only [abs_mul, abs_of_nonneg (hQ i j), le_refl]

variable [DecidableEq ι]

/-- The zero-diagonal shift at signed ceiling `s`. -/
def shift (s : ℝ) (G : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  1 + (s / (1 - s)) • Matrix.of (fun _ _ => 1) - (1 - s)⁻¹ • G

omit [Fintype ι] in
theorem shift_h (s : ℝ) (G : Matrix ι ι ℝ) (hpos : G.PosSemidef) :
    (shift s G).IsHermitian := by
  unfold shift
  have hJ : (Matrix.of (fun _ _ : ι => (1 : ℝ))).IsHermitian := isHermitian_iff_isSymm.mpr (by rfl)
  exact (isHermitian_one.add (hJ.smul (IsSelfAdjoint.all _))).sub (hpos.isHermitian.smul (IsSelfAdjoint.all _))

omit [Fintype ι] in
theorem shift_submatrix (s : ℝ) (G : Matrix ι ι ℝ) {κ : Type*} [DecidableEq κ]
    (e : κ → ι) (he : Function.Injective e) :
    (shift s G).submatrix e e = shift s (G.submatrix e e) := by
  ext i j
  simp [shift, one_apply, he.eq_iff]

variable {G : Matrix ι ι ℝ} {s : ℝ}

omit [Fintype ι] in
theorem shift_diag (hs' : s < 1) (hdiag : ∀ i, G i i = 1) (i : ι) :
    shift s G i i = 0 := by
  simp [shift, hdiag]
  field_simp [(sub_pos.mpr hs').ne']
  ring

omit [Fintype ι] in
theorem shift_offdiag (s : ℝ) (G : Matrix ι ι ℝ) {i j : ι} (h : i ≠ j) :
    shift s G i j = (s - G i j) / (1 - s) := by
  simp [shift, one_apply, h, sub_mul, div_eq_mul_inv, mul_comm]

omit [Fintype ι] in
theorem shift_nonneg (hs' : s < 1) (hdiag : ∀ i, G i i = 1)
    (hceil : ∀ i j, i ≠ j → G i j ≤ s) (i j : ι) : 0 ≤ shift s G i j := by
  by_cases hij : i = j
  · subst j
    exact (shift_diag hs' hdiag i).ge
  rw [shift_offdiag s G hij]
  exact div_nonneg (sub_nonneg.mpr (hceil _ _ hij)) (sub_nonneg.mpr hs'.le)

theorem shift_dot (G : Matrix ι ι ℝ) (s : ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (shift s G *ᵥ x) =
      x ⬝ᵥ x + s / (1 - s) * (∑ i, x i) ^ 2 - (1 - s)⁻¹ * (x ⬝ᵥ (G *ᵥ x)) := by
  have hJ : x ⬝ᵥ (Matrix.of (fun _ _ => 1) *ᵥ x) = (∑ i, x i) ^ 2 := by
    simp [dotProduct, mulVec, sq, sum_mul]
  simp only [shift, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_add, dotProduct_smul, hJ, smul_eq_mul]

theorem shift_dot_le (hs : 0 < s) (hs' : s < 1) (hpos : G.PosSemidef) (x : ι → ℝ) :
    x ⬝ᵥ (shift s G *ᵥ x) ≤ (1 + Fintype.card ι * (s / (1 - s))) * (x ⬝ᵥ x) := by
  have hg : 0 ≤ x ⬝ᵥ (G *ᵥ x) := by simpa using hpos.dotProduct_mulVec_nonneg x
  have ht : 0 < 1 - s := sub_pos.mpr hs'
  rw [shift_dot]
  linarith only [mul_le_mul_of_nonneg_left (sum_sq_bound x) (div_pos hs ht).le,
    mul_nonneg (inv_nonneg.mpr ht.le) hg]

theorem abs_shift_dot_le (hs : 0 < s) (hs' : s < 1) (hpos : G.PosSemidef)
    (hdiag : ∀ i, G i i = 1) (hceil : ∀ i j, i ≠ j → G i j ≤ s) (x : ι → ℝ) :
    |x ⬝ᵥ (shift s G *ᵥ x)| ≤ (1 + Fintype.card ι * (s / (1 - s))) * (x ⬝ᵥ x) := by
  refine (abs_dot_mulVec_le _ (shift_nonneg hs' hdiag hceil) x).trans ?_
  simpa only [dotProduct, ← sq, sq_abs] using shift_dot_le hs hs' hpos (fun i => |x i|)

theorem gram_le_dot_aux (hs : 0 < s) (hs' : s < 1) (hpos : G.PosSemidef)
    (hdiag : ∀ i, G i i = 1) (hceil : ∀ i j, i ≠ j → G i j ≤ s) (x : ι → ℝ) :
    x ⬝ᵥ (G *ᵥ x) ≤
      (1 - s) * ((2 + Fintype.card ι * (s / (1 - s))) * (x ⬝ᵥ x) +
        s / (1 - s) * (∑ i, x i) ^ 2) := by
  have h := (abs_le.mp (abs_shift_dot_le hs hs' hpos hdiag hceil x)).1
  rw [shift_dot] at h
  rw [← inv_mul_le_iff₀ (sub_pos.mpr hs')]
  linarith only [h]

theorem gram_le_dot (hs : 0 < s) (hs' : s < 1) (hpos : G.PosSemidef)
    (hdiag : ∀ i, G i i = 1) (hceil : ∀ i j, i ≠ j → G i j ≤ s) (x : ι → ℝ) :
    x ⬝ᵥ (G *ᵥ x) ≤
      2 * (1 - s) * (1 + Fintype.card ι * (s / (1 - s))) * (x ⬝ᵥ x) := by
  refine (gram_le_dot_aux hs hs' hpos hdiag hceil x).trans ?_
  have ht : 0 < 1 - s := sub_pos.mpr hs'
  linarith only [mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sum_sq_bound x) (div_pos hs ht).le) ht.le]

theorem gram_le_dot_zero (hs : 0 < s) (hs' : s < 1) (hpos : G.PosSemidef)
    (hdiag : ∀ i, G i i = 1) (hceil : ∀ i j, i ≠ j → G i j ≤ s) (x : ι → ℝ)
    (hx : ∑ i, x i = 0) :
    x ⬝ᵥ (G *ᵥ x) ≤
      (1 - s) * (2 + Fintype.card ι * (s / (1 - s))) * (x ⬝ᵥ x) := by
  simpa [hx, mul_assoc] using gram_le_dot_aux hs hs' hpos hdiag hceil x

end SC.Spectral
