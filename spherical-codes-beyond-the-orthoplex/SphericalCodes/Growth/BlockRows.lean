import SphericalCodes.Growth.Cross
import SphericalCodes.Spectral.Polynomial

/-! # Second moment on the exceptional block -/

noncomputable section
namespace SC.Growth
open EndStatement Finset Matrix SC.Spectral
open scoped RealInnerProductSpace

variable {d n m b k : ℕ} {s δ : ℝ} {x : Fin n → Space d}

lemma shift_cross {u v : ℝ} (hs : s ≤ 1/2) (hu : u ≤ s) (hv : v ≤ s) :
    ((s-u)/(1-s))^2 + ((s-v)/(1-s))^2 ≤ 16 * (s - (2:ℝ)⁻¹ * (u+v))^2 := by
  have h1 (w : ℝ) (hw : w ≤ s) : ((s-w)/(1-s))^2 ≤ (2*(s-w))^2 := by
    have hd : 0 < 1-s := by linarith
    apply pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hw) hd.le)
    rw [div_le_iff₀ hd]
    linarith only [mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hs)]
  linarith only [h1 u hu, h1 v hv, mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]

theorem block_rows (P : Pairing x δ m b) (h : Code x s) (hs : 0 < s) (hs' : s ≤ 1/2)
    (hn : n = 2*d+k) :
    b - 5 * (1 + n * (s/(1-s)))^3 - 16 * cross P s ≤
      (shift s (gram ℝ P.Z) * shift s (gram ℝ P.Z)).trace := by
  let Q := shift s (gram ℝ x)
  let R := shift s (gram ℝ P.Z)
  let f := fun j : Fin b => P.e (.inr j)
  have hf : Function.Injective f := P.e.injective.comp Sum.inr_injective
  have he : Q.submatrix f f = R := shift_submatrix s (gram ℝ x) f hf
  have hQ : Q.IsHermitian := shift_h s _ (posSemidef_gram ℝ x)
  have hR : R.IsHermitian := shift_h s _ (posSemidef_gram ℝ P.Z)
  have hall := diagonal_bound (gram ℝ x) s d k hs (by linarith)
    (posSemidef_gram _ _) h.1 h.2 (gram_rank_le x) (by simpa)
  rw [Fintype.card_fin] at hall
  have hsub : ∑ j, |(Q * Q) (f j) (f j) - 1| ≤ 5 * (1 + n * (s/(1-s)))^3 := by
    apply le_trans _ hall
    rw [← Fintype.sum_equiv P.e _ (fun i => |(Q*Q) i i - 1|) (fun _ => rfl),
      Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => abs_nonneg _)
  have hrow (j : Fin b) : 1 - |(Q*Q) (f j) (f j) - 1| -
      16*(∑ i, (s-⟪P.Z j,P.U i⟫)^2) ≤ (R*R) j j := by
    have h1 := (abs_le.mp (le_rfl : |(Q*Q) (f j) (f j) - 1| ≤ _)).1
    rw [sq_diag hQ, ← Fintype.sum_equiv P.e _ (fun l => Q (f j) l ^ 2) (fun _ => rfl),
      Fintype.sum_sum_type, Fintype.sum_sum_type] at h1 ⊢
    have hc (i : Fin m) :
        Q (f j) (P.e (.inl (.inl i))) ^ 2 + Q (f j) (P.e (.inl (.inr i))) ^ 2 ≤
          16 * (s-⟪P.Z j,P.U i⟫)^2 := by
      unfold Q
      rw [shift_offdiag _ _ (by simp [f]), shift_offdiag _ _ (by simp [f]),
        Pairing.U, real_inner_smul_right, inner_add_right]
      exact shift_cross hs' (P.offZ h i true j) (P.offZ h i false j)
    have hs2 := sum_le_sum (s := univ) fun i _ => hc i
    rw [sum_add_distrib, ← Finset.mul_sum] at hs2
    have h3 : (∑ i, Q (f j) (P.e (.inr i))^2) = (R*R) j j := by
      rw [sq_diag hR, ← he]
      rfl
    linarith only [h1, h3, hs2]
  have hb := sum_le_sum (s := univ) fun j _ => hrow j
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, ← Finset.mul_sum, ← Spectral.trace_sum] at hb
  change _ ≤ (R*R).trace
  unfold cross
  linarith only [hb, hsub]

end SC.Growth
