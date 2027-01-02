import SphericalCodes.Growth.Cross
import SphericalCodes.Growth.Exceptional

/-!
# The joint second moment

The ambient frame inequality follows by taking the squared Frobenius
norm after subtracting twice the identity. We estimate the paired part
directly by summing squares over the four endpoints. No choice of an
ambient basis is needed in the estimates on individual pairs.
-/

noncomputable section
namespace SC.Growth
open EndStatement Finset Matrix SC.Spectral
open scoped RealInnerProductSpace

variable {d n m b k : ℕ} {s δ : ℝ} {x : Fin n → Space d}

private lemma lower_frame {ι : Type} [Fintype ι] {v : ι → Space d} (h : Code v s) :
    4 * Fintype.card ι - (4:ℝ) * d ≤ frobSq (gram ℝ v) := by
  classical
  let A : Matrix (Fin d) ι ℝ := Matrix.of fun i j => v j i
  let C := A * Aᵀ
  have hg : gram ℝ v = Aᵀ * A := by
    ext i j
    simp [gram_apply, A, mul_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, mul_comm]
  have hc : C.IsHermitian := by
    exact isHermitian_mul_conjTranspose_self A
  have ht : C.trace = Fintype.card ι := by
    rw [show C = A * Aᵀ by rfl, trace_mul_comm, ← hg, Spectral.trace_sum]
    simp [gram_apply, code_norm h]
  have he : frobSq (gram ℝ v) = frobSq C := by
    rw [← trace_mul_self hc, ← trace_mul_self (isHermitian_gram _ _), hg]
    unfold C
    rw [← Matrix.mul_assoc, trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  have hs := sum_le_sum (s := univ) fun i _ =>
    show 4*C i i - 4 ≤ ∑ j, C i j ^ 2 from
      (show 4*C i i - 4 ≤ C i i ^ 2 by nlinarith [sq_nonneg (C i i - 2)]).trans
      (single_le_sum (f := fun j => C i j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _))
  simp only [sum_sub_distrib, ← Finset.mul_sum, ← Spectral.trace_sum, ht, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hs
  rw [he, frobSq]
  linarith only [hs]

variable (P : Pairing x δ m b)

/-- The four entries in the pair-by-pair Gram block. -/
def pairSquare (i j : Fin m) :=
  ⟪P.X i, P.X j⟫^2 + ⟪P.X i, P.Y j⟫^2 + ⟪P.Y i, P.X j⟫^2 + ⟪P.Y i, P.Y j⟫^2

private lemma four_squares {x y z w u : ℝ}
    (hx : x ≤ s) (hy : y ≤ s) (hz : z ≤ s) (hw : w ≤ s) (he : 4*u = x+y+z+w) :
    x^2 + y^2 + z^2 + w^2 ≤ 16*u^2 - 24*s*u + 12*s^2 := by
  have h : u = (x+y+z+w)/4 := by linarith
  rw [h]
  have hx' := sub_nonneg.mpr hx
  have hy' := sub_nonneg.mpr hy
  have hz' := sub_nonneg.mpr hz
  have hw' := sub_nonneg.mpr hw
  linarith only [mul_nonneg hx' hy', mul_nonneg hx' hz', mul_nonneg hx' hw',
    mul_nonneg hy' hz', mul_nonneg hy' hw', mul_nonneg hz' hw']

private lemma pair_bound (h : Code x s) (i j : Fin m) :
    pairSquare P i j ≤ 16*⟪P.U i, P.U j⟫^2 - 24*s*⟪P.U i, P.U j⟫ + 12*s^2 +
      if i = j then 4 - 8*‖P.U i‖^2 + 24*s*‖P.U i‖^2 else 0 := by
  by_cases hij : i = j
  · subst j
    have hx : ⟪P.X i, P.X i⟫ = 1 := h.1 _
    have hy : ⟪P.Y i, P.Y i⟫ = 1 := h.1 _
    have hxy : ⟪P.X i, P.Y i⟫ = 2*‖P.U i‖^2 - 1 := by linarith only [P.center h i]
    rw [if_pos rfl, pairSquare, real_inner_self_eq_norm_sq (P.U i), hx, hy,
      real_inner_comm (P.X i), hxy]
    nlinarith only [sq_nonneg s, sq_nonneg (‖P.U i‖^2)]
  rw [if_neg hij, add_zero]
  exact four_squares (P.endpoint_le h i j hij true true) (P.endpoint_le h i j hij true false)
    (P.endpoint_le h i j hij false true) (P.endpoint_le h i j hij false false)
    (by simp only [Pairing.U,
      real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right]; ring)

private lemma pair_frame (h : Code x s) (hs : 0 < s) :
    ∑ i, ∑ j, pairSquare P i j ≤ 16*frobSq (gram ℝ P.U) + 12*(m*s)^2 +
      (4*m - 8*(∑ i, ‖P.U i‖^2) + 24*s*(∑ i, ‖P.U i‖^2)) := by
  have h1 := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => pair_bound P h i j
  have h2 : 0 ≤ ∑ i, ∑ j, ⟪P.U i, P.U j⟫ := by
    simpa only [gram_apply, mul_one, one_mul] using
      sum_psd (posSemidef_gram ℝ P.U) (fun _ => 1)
  simp only [sum_add_distrib, sum_sub_distrib, sum_ite_eq, mem_univ, ↓reduceIte, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at h1
  simp only [frobSq, gram_apply]
  linarith only [h1, mul_nonneg hs.le h2]

private lemma mixed_frame (h : Code x s) (hs : 0 < s) :
    ∑ j, ∑ i, (⟪P.Z j, P.X i⟫^2 + ⟪P.Z j, P.Y i⟫^2) ≤ 4*cross P s + 2*b*m*s^2 := by
  have hs' : ∑ j, ∑ i, (⟪P.Z j, P.X i⟫^2 + ⟪P.Z j, P.Y i⟫^2) ≤
      ∑ j, ∑ i, (4*(s - ⟪P.Z j, P.U i⟫)^2 + 2*s^2) := by
    refine sum_le_sum fun j _ => sum_le_sum fun i _ => ?_
    have h1 : ⟪P.Z j, P.X i⟫ ≤ s := P.offZ h i true j
    have h2 : ⟪P.Z j, P.Y i⟫ ≤ s := P.offZ h i false j
    rw [Pairing.U, real_inner_smul_right, inner_add_right]
    linarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2),
      mul_nonneg hs.le (sub_nonneg.mpr h1), mul_nonneg hs.le (sub_nonneg.mpr h2)]
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum] at hs'
  unfold cross
  simp only [sum_add_distrib]
  linarith only [hs']

private lemma split_frame :
    frobSq (gram ℝ (Sum.elim (Sum.elim P.X P.Y) P.Z)) =
      (∑ i, ∑ j, pairSquare P i j) +
      2*(∑ j, ∑ i, (⟪P.Z j, P.X i⟫^2 + ⟪P.Z j, P.Y i⟫^2)) + frobSq (gram ℝ P.Z) := by
  have hx : (∑ i, ∑ j, ⟪P.X i,P.Z j⟫^2) = ∑ j, ∑ i, ⟪P.Z j,P.X i⟫^2 := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [real_inner_comm]
  have hy : (∑ i, ∑ j, ⟪P.Y i,P.Z j⟫^2) = ∑ j, ∑ i, ⟪P.Z j,P.Y i⟫^2 := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [real_inner_comm]
  simp only [frobSq, pairSquare, gram_apply, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, sum_add_distrib]
  linarith only [hx, hy]

/-- Uniform bound for the exceptional-block error. -/
def oddError (s b : ℝ) (N : ℕ) : ℝ :=
  let p := s / (1-s)
  let w := 1 + b*p
  b*(4*p + 4*p^2) + 3*(b*s)^2 + 2*(b + (N*w^4 + w^(2*N+3))) / N

/-- Simultaneous lower bound on the center second moment, including
both the excess and the defects at all the exceptional labels. -/
theorem joint_frame (h : Code x s) (hs : 0 < s) (hs' : s < 1) (hn : n = 2*d+k)
    (hk : 1 ≤ k) (N : ℕ) (hN : 0 < N) :
    20*(∑ i, ‖P.U i‖^2) + (∑ i, SC.defect x i) + 6*k ≤
      48*frobSq (gram ℝ P.U) + 36*(m*s)^2 + 72*s*(∑ i, ‖P.U i‖^2) +
      24*cross P s + 12*b*m*s^2 + oddError s b N := by
  by_cases hsmall : n ≤ 1
  · have hd : d = 0 := by omega
    have hn' : 0 < n := by omega
    have hbad := code_norm h ⟨0, hn'⟩
    subst d
    have hz : x ⟨0, hn'⟩ = 0 := Subsingleton.elim _ _
    simp [hz] at hbad
  have hex (i : Fin n) : SC.defect x i ≤ 1+s := by
    have ht : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨j, hj⟩ := exists_ne i
    exact (SC.defect_le _ _ j).trans (add_le_add le_rfl (h.2 _ _ hj.symm))
  have he := exceptional N hN hs hs' (posSemidef_gram ℝ P.Z)
    (P.zcode h).1 (P.zcode h).2 (fun j => SC.defect x (P.e (.inr j)))
    (fun j => SC.defect_nonneg h _) (fun i j _ => SC.defect_le _ _ _) (fun i => hex _)
  simp only [Fintype.card_fin] at he
  have hl := lower_frame (P.code h)
  rw [split_frame P] at hl
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add] at hl
  have hcount : 2*(m:ℝ) + b = 2*d+k := by exact_mod_cast P.count.trans hn
  rw [P.account h]
  unfold oddError
  dsimp only
  linarith only [hcount, hl, he, pair_frame P h hs, mixed_frame P h hs]

end SC.Growth
