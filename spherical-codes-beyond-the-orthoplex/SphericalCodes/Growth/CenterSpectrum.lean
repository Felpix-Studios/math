import SphericalCodes.Spectral.Spectrum

/-!
# A cubic bound on the spectrum of the centers

We work with C = K − sJ. Its positive eigenvalues sum to at most tr K,
while the magnitudes of its negative eigenvalues sum to at most ms.
Subtracting C from its positive diagonal part gives an entrywise
nonnegative matrix. Its cubic trace controls tr C³ without interlacing.
-/

noncomputable section
namespace SC.Growth
open Finset Matrix SC.Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma trace_cube_sub (D C : Matrix ι ι ℝ) :
    ((D-C)^3).trace =
      (D*D*D).trace - 3*(D*D*C).trace + 3*(D*C*C).trace - (C^3).trace := by
  have h1 : (C*D*D).trace = (D*D*C).trace := by
    rw [trace_mul_cycle, trace_mul_cycle D C D]
  have h2 : (D*C*D).trace = (D*D*C).trace := trace_mul_cycle _ _ _
  have h3 : (C*D*C).trace = (D*C*C).trace := by
    rw [trace_mul_cycle, trace_mul_cycle C C D]
  have h4 : (C*C*D).trace = (D*C*C).trace := trace_mul_cycle _ _ _
  simp only [pow_succ, pow_zero, one_mul, sub_mul, mul_sub, trace_sub, h1, h2, h3, h4]
  ring

private lemma upper_cube {C : Matrix ι ι ℝ} {δ : ℝ}
    (hC : C.IsHermitian) (hd : 0 ≤ δ) (hdiag : ∀ i, C i i ≤ δ)
    (hoff : ∀ i j, i ≠ j → C i j ≤ 0) :
    (C^3).trace ≤ 3 * δ * frobSq C := by
  let u := fun i => max (C i i) 0
  let D := diagonal u
  have hu (i) : u i ≤ δ := max_le (hdiag i) hd
  have hp (i j) : 0 ≤ (D-C) i j := by
    by_cases hij : i = j
    · subst j
      simp [D, u]
    · simpa [D, diagonal_apply, hij] using hoff i j hij
  have h3 : 0 ≤ ((D-C)^3).trace :=
    sum_nonneg fun i _ => Matrix.pow_apply_nonneg hp _ i i
  rw [trace_cube_sub] at h3
  have h1 : (D*D*D).trace ≤ 3*(D*D*C).trace := by
    simp only [D, diagonal_mul_diagonal, Spectral.trace_sum, diagonal_apply_eq, diagonal_mul,
      Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold u
    rcases le_total (C i i) 0 with hi|hi
    · simp [max_eq_right hi]
    · rw [max_eq_left hi]
      linarith only [mul_nonneg (mul_nonneg hi hi) hi]
  have h2 : (D*C*C).trace ≤ δ * frobSq C := by
    rw [Matrix.mul_assoc, ← trace_mul_self hC, Spectral.trace_sum, Spectral.trace_sum, Finset.mul_sum]
    exact sum_le_sum fun i _ => by
      rw [show D = diagonal u by rfl, diagonal_mul]
      exact mul_le_mul_of_nonneg_right (hu i) (sq_diag_nn hC i)
  linarith only [h1, h2, h3]

private lemma cubic_eigenvalue {p M x u v : ℝ}
    (hp : 0 < p) (hu : 0 ≤ u) (hv : 0 ≤ v) (hM : v ≤ M) (hx : x = u - v) :
    2 * p * x^2 ≤ p^2 * u + x^3 + (2*p*M + M^2)*v := by
  rcases le_total 0 x with h|h
  · have hM' := hv.trans hM
    have h1 := mul_nonneg h (sq_nonneg (x-p))
    have h2 := mul_le_mul_of_nonneg_left (by linarith : x ≤ u) (sq_nonneg p)
    have h3 : 0 ≤ (2*p*M + M^2)*v := by positivity
    linarith only [h1, h2, h3]
  · have hx' : -x ≤ M := by linarith
    have hx'' : -x ≤ v := by linarith
    have hy := neg_nonneg.mpr h
    have h1 := mul_le_mul hx' hx'' hy (hy.trans hx')
    have h2 := mul_le_mul (pow_le_pow_left₀ hy hx' 2) hx'' hy (sq_nonneg M)
    linarith only [mul_nonneg (sq_nonneg p) hu, mul_le_mul_of_nonneg_left h1 hp.le, h2]

/-- A scalar inequality for each eigenvalue, summed in the eigenbasis
of the difference. Both summands can have arbitrary rank. -/
private lemma compare_moments {K J C : Matrix ι ι ℝ} {p : ℝ}
    (hp : 0 < p) (hK : K.PosSemidef) (hJ : J.PosSemidef)
    (hC : C.IsHermitian) (heq : C = K-J) :
    2*p*frobSq C ≤ p^2*K.trace + (C^3).trace + (2*p*J.trace + J.trace^2)*J.trace := by
  let B := basisMat hC
  let A := Bᵀ * K * B
  let D := Bᵀ * J * B
  have hA : A.PosSemidef := hK.conjTranspose_mul_mul_same B
  have hD : D.PosSemidef := hJ.conjTranspose_mul_mul_same B
  have hr : B * Bᵀ = 1 := basis_right hC
  have ha : ∑ i, A i i = K.trace := by rw [← Spectral.trace_sum, trace_mul_cycle, hr, one_mul]
  have hd : ∑ i, D i i = J.trace := by rw [← Spectral.trace_sum, trace_mul_cycle, hr, one_mul]
  have hbd (i : ι) : D i i ≤ J.trace := by
    rw [← hd]
    exact single_le_sum (f := fun j => D j j) (fun _ _ => hD.diag_nonneg) (mem_univ _)
  have hdiag : diagonal hC.eigenvalues = A - D := by
    rw [← basis_diag hC]
    change Bᵀ * C * B = _
    conv_lhs => arg 1; arg 2; rw [heq]
    rw [mul_sub, sub_mul]
  have hh (i : ι) : hC.eigenvalues i = A i i - D i i := by
    simpa only [diagonal_apply_eq, Matrix.sub_apply] using
      congrArg (fun M : Matrix ι ι ℝ => M i i) hdiag
  have hs := sum_le_sum (s := univ) fun i _ =>
    cubic_eigenvalue hp hA.diag_nonneg hD.diag_nonneg (hbd i) (hh i)
  simp only [sum_add_distrib, ← Finset.mul_sum, ha, hd] at hs
  rw [← trace_mul_self hC, trace_sq hC, trace_pow hC]
  exact hs

variable {K : Matrix ι ι ℝ} {δ s p : ℝ}

omit [DecidableEq ι] in
private lemma compare_squares (hs : 0 < s) (hoff : ∀ i j, i ≠ j → K i j ≤ s) :
    frobSq K ≤ frobSq (K - Matrix.of (fun _ _ => s)) +
      (Fintype.card ι * s) ^ 2 + 2 * s * K.trace := by
  classical
  have h : ∑ i, ∑ j, K i j ^ 2 ≤
      ∑ i, ∑ j, ((K i j - s) ^ 2 + s ^ 2 + if i = j then 2 * s * K i i else 0) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    split
    · rename_i h
      subst j
      nlinarith
    · rename_i h
      linarith only [mul_le_mul_of_nonneg_left (hoff i j h) hs.le]
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ,
    nsmul_eq_mul, ← Finset.mul_sum] at h
  simp only [frobSq, Matrix.sub_apply, of_apply, Spectral.trace_sum]
  linarith only [h]

/-- Spectral estimate for the center Gram, valid for any positive test
parameter p with 3δ ≤ 2p. -/
theorem spectral_center (hs : 0 < s) (hd : 0 ≤ δ) (hp : 0 < p) (hpd : 3 * δ ≤ 2 * p)
    (hK : K.PosSemidef) (hdiag : ∀ i, K i i ≤ δ) (hoff : ∀ i j, i ≠ j → K i j ≤ s) :
    let M := Fintype.card ι * s
    (2*p - 3*δ) * frobSq K ≤ p^2 * K.trace + M^3 + 4*p*M^2 + 4*p*s*K.trace := by
  let J := Matrix.of (fun _ _ : ι => s)
  have hJ : J.PosSemidef := by
    have h : ((s:ℝ) • vecMulVec (fun _ : ι => (1:ℝ)) (star (fun _ => (1:ℝ)))).PosSemidef :=
      (posSemidef_vecMulVec_self_star _).smul hs.le
    convert h using 1
    ext i j
    simp [J, vecMulVec]
  have hJt : J.trace = Fintype.card ι * s := by simp [J, Spectral.trace_sum]
  have hC := hK.isHermitian.sub hJ.isHermitian
  have h1 := compare_moments hp hK hJ hC rfl
  rw [hJt] at h1
  have h2 := upper_cube hC hd (fun i => (sub_le_self _ hs.le).trans (hdiag i))
    (fun i j h => sub_nonpos.mpr (hoff i j h))
  have h3 := mul_le_mul_of_nonneg_left (compare_squares hs hoff) (sub_nonneg.mpr hpd)
  have ht : 0 ≤ K.trace := sum_nonneg fun _ _ => hK.diag_nonneg
  have hn : 0 ≤ δ * ((Fintype.card ι * s)^2 + 2*s*K.trace) := by positivity
  dsimp only
  unfold J at h1 h2
  linarith only [h1, h2, h3, hn]

end SC.Growth
