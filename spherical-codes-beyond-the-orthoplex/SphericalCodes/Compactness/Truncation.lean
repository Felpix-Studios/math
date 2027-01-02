import SphericalCodes.Spectral.Bounds

/-! # Uniform finite-rank approximation of bounded step matrices

For each right singular vector retained at threshold `ε`, pair it with
its image under the matrix. Both vectors have uniformly bounded step
functions. The number retained is bounded independently of the order.
-/

noncomputable section
namespace SC.Compactness
open Matrix Finset Real SC.Spectral
open scoped Matrix.Norms.L2Operator

variable {m r : ℕ} {L ε : ℝ} {B : Matrix (Fin m) (Fin m) ℝ}

private theorem row_sq (g : Fin m → ℝ) (h : ∀ i, m * |g i| ≤ L) :
    (m:ℝ) * (∑ i, (g i)^2) ≤ L^2 := by
  by_cases hm : m = 0
  · simp [hm, sq_nonneg]
  have hp : (0:ℝ) < m := by positivity
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc, ← sq, mul_sum]
  refine (sum_le_sum (s := univ) (g := fun _ => L^2) fun i _ => ?_).trans_eq (by simp)
  simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ (by positivity) (h i) 2

private theorem diag_le (h : ∀ i j, m * |B i j| ≤ L) (i : Fin m) :
    (m:ℝ) * (Bᵀ * B) i i ≤ L^2 := by
  simpa only [Matrix.mul_apply, transpose_apply, sq] using
    row_sq (fun j => B j i) (fun j => h j i)

private theorem trace_le (h : ∀ i j, m * |B i j| ≤ L) :
    (Bᵀ * B).trace ≤ L^2 := by
  by_cases hm : m = 0
  · subst m
    simp [trace, sq_nonneg]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < m by positivity)
  rw [trace, mul_sum]
  simpa using sum_le_sum (s := univ) fun i _ => diag_le h i

private theorem left_bound (hL : 0 ≤ L) (h : ∀ i j, m * |B i j| ≤ L)
    (hQ : (Bᵀ * B).IsHermitian) (j i : Fin m) :
    |√(m:ℝ) * (B * basisMat hQ) i j| ≤ L := by
  have hcs := sum_mul_sq_le_sq_mul_sq univ (B i) (fun k => basisMat hQ k j)
  rw [basis_col_norm hQ, mul_one] at hcs
  apply (sq_le_sq₀ (abs_nonneg _) hL).mp
  rw [sq_abs, mul_pow, sq_sqrt (by positivity), Matrix.mul_apply]
  exact (mul_le_mul_of_nonneg_left hcs (Nat.cast_nonneg _)).trans (row_sq _ (h i))

private theorem right_bound (hL : 0 ≤ L) (he : 0 < ε) (h : ∀ i j, m * |B i j| ≤ L)
    (hQ : (Bᵀ * B).PosSemidef) (j : Fin m) (hj : ε^2 < hQ.isHermitian.eigenvalues j)
    (i : Fin m) : |√(m:ℝ) * basisMat hQ.isHermitian i j| ≤ L/ε := by
  let U := basisMat hQ.isHermitian
  let e := hQ.isHermitian.eigenvalues
  have hsum : ∑ k, e k * (U i k)^2 = (Bᵀ * B) i i := by
    conv_rhs => rw [diag_basis hQ.isHermitian, Matrix.mul_apply]
    exact sum_congr rfl fun k _ => by rw [mul_diagonal, transpose_apply]; unfold e U; ring
  have hd : ε^2 * (U i j)^2 ≤ (Bᵀ * B) i i := by
    rw [← hsum]
    exact (mul_le_mul_of_nonneg_right hj.le (sq_nonneg _)).trans
      (single_le_sum (f := fun k => e k * (U i k)^2)
        (fun k _ => mul_nonneg (hQ.eigenvalues_nonneg k) (sq_nonneg _)) (mem_univ j))
  rw [le_div_iff₀ he]
  apply (sq_le_sq₀ (by positivity) hL).mp
  rw [mul_pow, sq_abs, mul_pow, sq_sqrt (by positivity)]
  change ↑m * (U i j)^2 * ε^2 ≤ _
  linarith only [(mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)).trans (diag_le h i)]

private theorem tail_norm (hQ : (Bᵀ * B).PosSemidef) (he : 0 < ε) :
    let U := basisMat hQ.isHermitian
    let S : Finset (Fin m) := {j | ε^2 < hQ.isHermitian.eigenvalues j}
    ‖B - ∑ j ∈ S, vecMulVec (fun i => (B * U) i j) (fun i => U i j)‖ ≤ ε := by
  intro U S
  let a (i : Fin m) : ℝ := if i ∈ S then 0 else 1
  have hcut : B - ∑ j ∈ S, vecMulVec (fun i => (B * U) i j) (fun i => U i j) =
      B * U * diagonal a * Uᵀ := by
    have hb : B * U * Uᵀ = B := by rw [Matrix.mul_assoc, basis_right, mul_one]
    conv_lhs => lhs; rw [← hb]
    ext i k
    rw [Matrix.sub_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.mul_apply,
      ← Fintype.sum_extend_by_zero S, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_diagonal]
    by_cases hj : j ∈ S <;> simp [hj, a, vecMulVec]
  rw [hcut]
  have hr : ‖B * U * diagonal a * Uᵀ‖ = ‖B * U * diagonal a‖ :=
    CStarRing.norm_mul_coe_unitary _ (star hQ.isHermitian.eigenvectorUnitary)
  rw [hr]
  have hd : (B * U * diagonal a)ᵀ * (B * U * diagonal a) =
      diagonal (fun j => a j * hQ.isHermitian.eigenvalues j * a j) := by
    rw [transpose_mul, diagonal_transpose, transpose_mul]
    have hg : Uᵀ * Bᵀ * (B * U) = diagonal hQ.isHermitian.eigenvalues := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc Uᵀ, basis_diag hQ.isHermitian]
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (diagonal a), hg, diagonal_mul_diagonal,
      diagonal_mul_diagonal]
  apply (sq_le_sq₀ (norm_nonneg _) he.le).mp
  rw [sq ‖_‖, ← l2_opNorm_conjTranspose_mul_self, conjTranspose_eq_transpose_of_trivial, hd,
    l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (sq_nonneg _)]
  intro i
  by_cases hi : i ∈ S
  · simp [a,hi, sq_nonneg]
  · have hh : hQ.isHermitian.eigenvalues i ≤ ε^2 := le_of_not_gt fun h =>
      hi (mem_filter.mpr ⟨mem_univ _, h⟩)
    simpa [a,hi, Real.norm_eq_abs, abs_of_nonneg (hQ.eigenvalues_nonneg i)] using hh

private theorem padding (S : Finset (Fin m)) (hs : S.card ≤ r)
    (X Y : Fin m → Fin m → ℝ) (hL : 0 ≤ L)
    (h : ∀ j ∈ S, ∀ i, |√(m:ℝ) * X j i| ≤ L ∧ |√(m:ℝ) * Y j i| ≤ L) :
    ∃ x y : Fin r → Fin m → ℝ,
      (∀ j i, |√(m:ℝ) * x j i| ≤ L ∧ |√(m:ℝ) * y j i| ≤ L) ∧
      ∑ j, vecMulVec (x j) (y j) = ∑ j ∈ S, vecMulVec (X j) (Y j) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card S ≤ Fintype.card (Fin r) by simpa using hs)
  let x := Function.extend f (fun j : S => X j.val) (fun _ => 0)
  let y := Function.extend f (fun j : S => Y j.val) (fun _ => 0)
  have hx (j : S) : x (f j) = X j.val := f.injective.extend_apply _ _ j
  have hy (j : S) : y (f j) = Y j.val := f.injective.extend_apply _ _ j
  refine ⟨x,y,?_,?_⟩
  · intro j i
    by_cases hj : ∃ k, f k = j
    · obtain ⟨k,rfl⟩ := hj
      rw [hx,hy]
      exact h _ k.property i
    · simp [x,y,Function.extend_apply' _ _ _ hj,hL]
  · rw [← sum_attach S, ← sum_subset (subset_univ (univ.image f)) ?_, sum_image f.injective.injOn]
    · exact sum_congr rfl fun j _ => by rw [hx,hy]
    intro j _ hj
    have hh : ¬∃ k, f k = j := by simpa using hj
    ext i k
    simp [x,Function.extend_apply' _ _ _ hh,vecMulVec]

/-- Rank-one approximants with a rank and pointwise bound independent of `m`. -/
theorem truncate (hL : 0 ≤ L) (he : 0 < ε) (h : ∀ i j, m * |B i j| ≤ L) :
    ∃ x y : Fin ⌈L^2 / ε^2⌉₊ → Fin m → ℝ,
      (∀ j i, |√(m:ℝ) * x j i| ≤ L + L/ε ∧ |√(m:ℝ) * y j i| ≤ L + L/ε) ∧
      ‖B - ∑ j, vecMulVec (x j) (y j)‖ ≤ ε := by
  have hQ : (Bᵀ * B).PosSemidef := posSemidef_conjTranspose_mul_self B
  let U := basisMat hQ.isHermitian
  let e := hQ.isHermitian.eigenvalues
  let S : Finset (Fin m) := {j | ε^2 < e j}
  have hs : S.card ≤ ⌈L^2 / ε^2⌉₊ := by
    have hc : (S.card : ℝ) * ε^2 ≤ L^2 := by
      calc
        _ = ∑ _ ∈ S, ε^2 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ S, e j := sum_le_sum fun j hj => (show ε^2 < e j from (mem_filter.mp hj).2).le
        _ ≤ ∑ j, e j := sum_le_univ_sum_of_nonneg hQ.eigenvalues_nonneg
        _ ≤ L^2 := (trace_eig hQ.isHermitian).symm.trans_le (trace_le h)
    exact_mod_cast (le_div_iff₀ (by positivity : 0 < ε^2)).mpr hc |>.trans (Nat.le_ceil _)
  obtain ⟨x,y,hxy,heq⟩ := padding S hs (fun j i => (B * U) i j) (fun j i => U i j)
    (show 0 ≤ L + L/ε by positivity) (fun j hj i =>
      ⟨(left_bound hL h hQ.isHermitian j i).trans (le_add_of_nonneg_right (by positivity)),
       (right_bound hL he h hQ j (mem_filter.mp hj).2 i).trans (le_add_of_nonneg_left hL)⟩)
  refine ⟨x,y,hxy,?_⟩
  rw [heq]
  exact tail_norm hQ he

end SC.Compactness
