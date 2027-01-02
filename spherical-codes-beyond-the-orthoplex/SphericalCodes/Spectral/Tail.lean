import SphericalCodes.Spectral.Cube

/-! # Cubic tails on principal blocks

A tangent line to the cubic at any point below −2 is a global minorant of
`lowerCube`. Applying it to the overlaps between the two eigenbases gives
the tail estimate directly, including for an empty block.
-/

noncomputable section
namespace SC.Spectral
open Matrix Finset
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {Z : Matrix ι ι ℝ}

omit [DecidableEq κ] in
theorem sum_inj_le (f : κ → ι) (hf : Function.Injective f)
    (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i) : ∑ i, g (f i) ≤ ∑ i, g i := by
  rw [← sum_image hf.injOn]
  exact sum_le_univ_sum_of_nonneg hg

theorem overlap (hZ : Z.IsHermitian) (f : κ → ι) (hf : Function.Injective f)
    (hQ : (Z.submatrix f f).IsHermitian) :
    ∃ p : ι → κ → ℝ, (∀ i j, 0 ≤ p i j) ∧ (∀ j, ∑ i, p i j = 1) ∧
      (∀ i, ∑ j, p i j ≤ 1) ∧
      ∀ j, (∑ i, p i j * hZ.eigenvalues i) = hQ.eigenvalues j := by
  let A := (basisMat hZ).submatrix f id
  let B := basisMat hQ
  let P := Aᵀ * B
  have ha : A * Aᵀ = 1 := by
    unfold A
    rw [transpose_submatrix, ← submatrix_mul _ _ f id f Function.bijective_id, basis_right,
      submatrix_one f hf]
  have hq : A * diagonal hZ.eigenvalues * Aᵀ = Z.submatrix f f := by
    conv_rhs => rw [diag_basis hZ]
    rw [submatrix_mul _ _ f id f Function.bijective_id, submatrix_mul _ _ f id id
      Function.bijective_id]
    rfl
  have hl : Pᵀ * P = 1 := by
    unfold P
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc A, ha, one_mul]
    exact basis_left hQ
  have hr : P * Pᵀ = Aᵀ * A := by
    unfold P
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc B,
      show B * Bᵀ = 1 from basis_right hQ, Matrix.one_mul]
  have hd : Pᵀ * diagonal hZ.eigenvalues * P = diagonal hQ.eigenvalues := by
    unfold P
    rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc, Matrix.mul_assoc Bᵀ A,
      Matrix.mul_assoc Bᵀ, hq]
    exact basis_diag hQ
  refine ⟨fun i j => P i j ^ 2, fun _ _ => sq_nonneg _, ?_, ?_, ?_⟩
  · intro j
    simpa [mul_apply, sq] using congrArg (fun X => X j j) hl
  · intro i
    have hh : (∑ j, P i j ^ 2) = ∑ j, basisMat hZ (f j) i ^ 2 := by
      simpa [mul_apply, A, sq] using congrArg (fun X => X i i) hr
    rw [hh]
    exact (sum_inj_le f hf (fun j => basisMat hZ j i ^ 2) fun _ => sq_nonneg _).trans_eq
      (basis_col_norm hZ i)
  · intro j
    have hh : (Pᵀ * diagonal hZ.eigenvalues * P) j j = hQ.eigenvalues j := by
      rw [hd, diagonal_apply_eq]
    refine Eq.trans ?_ hh
    rw [mul_apply]
    exact sum_congr rfl fun i _ => by rw [mul_diagonal, transpose_apply]; ring

private theorem tangent {u : ℝ} (hu : u < -2) (x : ℝ) :
    2 + 2 * u ^ 3 + (3 - 3 * u ^ 2) * x ≤ lowerCube x := by
  unfold lowerCube
  split
  · nlinarith only [mul_nonneg (sq_nonneg (x - u)) (show 0 ≤ -(x + 2 * u) by linarith)]
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg (show 3 - 3 * u ^ 2 ≤ 0 by nlinarith)
      (show 0 ≤ x by linarith), mul_nonpos_of_nonpos_of_nonneg (show u + 2 ≤ 0 by linarith)
        (sq_nonneg u)]

private theorem tail_scalar {M u : ℝ} (hm : 2 < M) (hu : u < -M) :
    (1 - 3 / M ^ 2) * |u| ^ 3 ≤ 2 + 2 * u ^ 3 + (3 - 3 * u ^ 2) * u := by
  have hn : 0 < M := by linarith
  rw [abs_of_neg (by linarith : u < 0)]
  field_simp
  nlinarith only [sq_nonneg M, mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hn.le (show M ≤ -u by linarith) 2) (show 0 ≤ -u by linarith)]

theorem tail_sum (hZ : Z.IsHermitian) (f : κ → ι) (hf : Function.Injective f)
    (hQ : (Z.submatrix f f).IsHermitian) {M : ℝ} (hm : 2 < M) :
    (1 - 3 / M ^ 2) * ∑ j, (if hQ.eigenvalues j < -M then |hQ.eigenvalues j| ^ 3 else 0) ≤
      ∑ i, lowerCube (hZ.eigenvalues i) := by
  obtain ⟨p,hp,hcol,hrow,he⟩ := overlap hZ f hf hQ
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ j, ∑ i, p i j * lowerCube (hZ.eigenvalues i) := by
      refine sum_le_sum fun j _ => ?_
      split
      next hu =>
        refine (tail_scalar hm hu).trans ?_
        refine le_trans ?_ (sum_le_sum (s := univ)
          fun i _ => mul_le_mul_of_nonneg_left
            (tangent (show hQ.eigenvalues j < -2 by linarith) (hZ.eigenvalues i)) (hp i j))
        simp only [mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul, hcol, one_mul]
        have haux (a : ℝ) : ∑ i, p i j * a * hZ.eigenvalues i = a * hQ.eigenvalues j := by
          conv_rhs => rw [← he j, mul_sum]
          exact sum_congr rfl fun i _ => by ring
        rw [haux]
      next =>
        rw [mul_zero]
        exact sum_nonneg fun i _ => mul_nonneg (hp i j) (lowerCube_nn _)
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [← sum_mul]
      exact mul_le_of_le_one_left (lowerCube_nn _) (hrow i)

theorem shift_tail (G : Matrix ι ι ℝ) (s : ℝ) (d k : ℕ) (hs : 0 < s) (hs' : s < 1)
    (hpos : G.PosSemidef) (hdiag : ∀ i, G i i = 1)
    (hceil : ∀ i j, i ≠ j → G i j ≤ s) (hrank : G.rank ≤ d) (hn : Fintype.card ι = 2*d+k)
    (f : κ → ι) (hf : Function.Injective f) (M : ℝ) (hm : 2 < M)
    (hQ : ((shift s G).submatrix f f).IsHermitian) :
    (∑ j, if hQ.eigenvalues j < -M then |hQ.eigenvalues j| ^ 3 else 0) ≤
      ((1 + Fintype.card ι * (s/(1-s)))^3 - 2*k)/(1 - 3/M^2) := by
  have hden : 0 < 1 - 3/M^2 := by
    rw [sub_pos, div_lt_one (by nlinarith : 0 < M ^ 2)]
    nlinarith
  rw [le_div_iff₀ hden, mul_comm]
  linarith only [tail_sum (shift_h s G hpos) f hf hQ hm, shift_cube hs hs' hpos hdiag hceil hrank hn]

end SC.Spectral
