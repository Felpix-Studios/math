import SphericalCodes.Spectral.Cube

/-! # The polynomial trace estimate

The diagonal of the absolute value of the matrix polynomial supplies
nonnegative weights bounding each off-diagonal entry by their mean.
-/

noncomputable section
namespace SC.Spectral
open Matrix Finset

def poly (t : ℝ) : ℝ := (t - 1) * (t + 1) ^ 2

theorem poly_id (t : ℝ) : poly t = t ^ 3 + t ^ 2 - t - 1 := by unfold poly; ring

theorem poly_lower {t : ℝ} (h : t ≤ 1) : |poly t| ≤ lowerCube t := by
  rcases h.eq_or_lt with rfl | h
  · norm_num [poly, lowerCube]
  unfold poly lowerCube
  rw [if_pos h, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le)
    (sq_nonneg _))]
  nlinarith [sq_nonneg (1 + t)]

theorem poly_upper {t C : ℝ} (h : 1 < t) (hb : t ≤ C) : |poly t| ≤ 4 * C ^ 3 := by
  unfold poly
  rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr h.le) (sq_nonneg _))]
  calc
    _ ≤ C * (2 * C) ^ 2 := by gcongr <;> linarith
    _ = _ := by ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Q G : Matrix ι ι ℝ}

def polyMat (A : Matrix ι ι ℝ) : Matrix ι ι ℝ := A ^ 3 + A ^ 2 - A - 1

theorem poly_trace (hQ : Q.IsHermitian) (hz : Q.trace = 0) :
    (∑ i, poly (hQ.eigenvalues i)) = (Q ^ 3).trace + (Q * Q).trace - Fintype.card ι := by
  simp only [poly_id, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ,
    mul_one, ← trace_eig hQ, hz, ← trace_pow hQ, sub_zero]
  rw [sq]

theorem diag_basis_entry (hQ : Q.IsHermitian) (k : ℕ) (i j : ι) :
    (Q ^ k) i j = ∑ l, basisMat hQ i l * (hQ.eigenvalues l ^ k) * basisMat hQ j l := by
  rw [diag_basis_pow hQ, mul_apply]
  exact sum_congr rfl fun l _ => by rw [mul_diagonal, transpose_apply]

theorem poly_entry (hQ : Q.IsHermitian) (i j : ι) :
    polyMat Q i j = ∑ l, basisMat hQ i l * poly (hQ.eigenvalues l) * basisMat hQ j l := by
  have h0 := diag_basis_entry hQ 0 i j
  have h1 := diag_basis_entry hQ 1 i j
  simp only [pow_zero] at h0
  simp only [pow_one] at h1
  rw [polyMat, Matrix.sub_apply, Matrix.sub_apply, Matrix.add_apply, h0, h1,
    diag_basis_entry hQ 3, diag_basis_entry hQ 2, ← sum_add_distrib, ← sum_sub_distrib,
    ← sum_sub_distrib]
  exact sum_congr rfl fun l _ => by rw [poly_id]; ring

theorem poly_weights (hQ : Q.IsHermitian) :
    ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ (∑ i, c i) = (∑ j, |poly (hQ.eigenvalues j)|) ∧
      ∀ i j, |polyMat Q i j| ≤ (c i + c j) / 2 := by
  refine ⟨fun i => ∑ j, basisMat hQ i j ^ 2 * |poly (hQ.eigenvalues j)|, ?_, ?_, ?_⟩
  · exact fun _ => sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (abs_nonneg _)
  · rw [sum_comm]
    exact sum_congr rfl fun j _ => by rw [← sum_mul, basis_col_norm, one_mul]
  intro i j
  rw [poly_entry hQ, ← sum_add_distrib, Finset.sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
  rw [abs_mul, abs_mul]
  have h := sq_nonneg (|basisMat hQ i l| - |basisMat hQ j l|)
  rw [sub_sq, sq_abs, sq_abs] at h
  linarith only [mul_nonneg h (abs_nonneg (poly (hQ.eigenvalues l)))]

theorem poly_sum_le (hQ : Q.IsHermitian) (h1 : #{i | 1 < hQ.eigenvalues i} ≤ 1)
    (C : ℝ) (hc : 1 ≤ C) (hb : ∀ i, hQ.eigenvalues i ≤ C) :
    (∑ i, |poly (hQ.eigenvalues i)|) ≤ 4 * C ^ 3 + ∑ i, lowerCube (hQ.eigenvalues i) := by
  have ha := sum_above_bound h1 (fun i => |poly (hQ.eigenvalues i)|)
    (show 0 ≤ 4 * C ^ 3 by
      have : 0 < C := by linarith
      positivity)
    (fun i hi => poly_upper hi (hb i))
  refine le_trans ?_ (add_le_add_left ha (∑ i, lowerCube (hQ.eigenvalues i)))
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  split
  · exact le_add_of_nonneg_right (lowerCube_nn _)
  · rw [zero_add]
    exact poly_lower (by order)

theorem poly_budget (G : Matrix ι ι ℝ) (s : ℝ) (d k : ℕ) (hs : 0 < s) (hs' : s < 1)
    (hpos : G.PosSemidef) (hdiag : ∀ i, G i i = 1) (hceil : ∀ i j, i ≠ j → G i j ≤ s)
    (hrank : G.rank ≤ d) (hn : Fintype.card ι = 2*d+k) :
    (∑ i, |poly ((shift_h s G hpos).eigenvalues i)|) + ((shift s G)^3).trace ≤
      5 * (1 + Fintype.card ι * (s/(1-s)))^3 := by
  let C := 1 + Fintype.card ι * (s/(1-s))
  have hc : 1 ≤ C := le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) (div_pos hs (sub_pos.mpr hs')).le)
  have hb := fun i => (abs_le.mp (shift_abs_bound hs hs' hpos hdiag hceil i)).2
  have h1 := shift_num_above hs' hpos
  have hQ := shift_h s G hpos
  have h := cube_le hQ (trace_shift hdiag hs') hn ((shift_num_below hs hs' hpos).trans hrank)
    h1 hc hb
  change _ ≤ 5 * C ^ 3
  linarith only [h, hc, poly_sum_le hQ h1 C hc hb, Nat.cast_nonneg (α := ℝ) k]

theorem diagonal_bound (G : Matrix ι ι ℝ) (s : ℝ) (d k : ℕ) (hs : 0 < s) (hs' : s < 1)
    (hpos : G.PosSemidef) (hdiag : ∀ i, G i i = 1) (hceil : ∀ i j, i ≠ j → G i j ≤ s)
    (hrank : G.rank ≤ d) (hn : Fintype.card ι = 2*d+k) :
    (∑ i, |(shift s G * shift s G) i i - 1|) ≤
      5 * (1 + Fintype.card ι * (s/(1-s)))^3 := by
  obtain ⟨c,_,hc,he⟩ := poly_weights (shift_h s G hpos)
  refine le_trans ?_ (poly_budget G s d k hs hs' hpos hdiag hceil hrank hn)
  rw [← hc, trace_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := abs_le.mp (he i i)
  simp only [polyMat, Matrix.sub_apply, Matrix.add_apply, shift_diag hs' hdiag, one_apply_eq,
    sq] at h
  have ht := pow_entry_nn (shift_nonneg hs' hdiag hceil) 3 i i
  rw [abs_le]
  constructor <;> linarith

end SC.Spectral
