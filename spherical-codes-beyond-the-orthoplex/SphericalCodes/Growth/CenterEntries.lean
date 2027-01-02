import SphericalCodes.Growth.Majorant
import SphericalCodes.Spectral.Rows

/-!
# The entrywise cube of the center Gram

For the shifted weights bᵢ = Kᵢᵢ + z, test K on b and its Schur
cube on b⁻¹. Combining the two quadratic forms with the second moment
gives a perfect square times Kᵢⱼ. Thus only positive entries need to
be estimated. The regularization z can be chosen independently of p.
-/

noncomputable section
namespace SC.Growth
open Finset Matrix SC.Spectral

private lemma small_entry {x s b c p z : ℝ} (hx : x ≤ s) (hs : 0 < s) (hp : 0 < p)
    (hz : 0 < z) (hb : z ≤ b) (hc : z ≤ c) :
    2*p*x^2 + x*(b*c) + p^2 * (x*(x*x) * (b⁻¹*c⁻¹)) ≤
      2*p*s^2 + s*(b*c) + p^2 * s^3 / z^2 := by
  have hb' := hz.trans_le hb
  have hc' := hz.trans_le hc
  rcases le_total x 0 with h | h
  · apply le_trans _ (by positivity : 0 ≤ 2*p*s^2 + s*(b*c) + p^2 * s^3 / z^2)
    have h1 := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (b*c + p*x))
    field_simp
    linarith only [h1]
  · have hbc : z^2 ≤ b*c := by rw [sq]; exact mul_le_mul hb hc hz.le hb'.le
    apply add_le_add (add_le_add (by gcongr) (by gcongr))
    rw [← mul_inv, ← div_eq_mul_inv, ← mul_div_assoc, ← sq, ← pow_succ']
    gcongr

private lemma diagonal_entry {x δ p z : ℝ} (hx : 0 ≤ x) (hd : x ≤ δ)
    (hp : 0 < p) (hz : 0 < z) :
    2*p*x^2 + x*((x+z)*(x+z)) + p^2 * (x*(x*x) * ((x+z)⁻¹*(x+z)⁻¹)) ≤
      (2*p*δ + (δ+z)^2 + p^2)*x := by
  have h1 : x * x ≤ δ * x := mul_le_mul_of_nonneg_right hd hx
  have h2 : x * ((x+z)*(x+z)) ≤ x * (δ+z)^2 := by
    rw [← sq]
    gcongr
  have h3 : x*(x*x) * ((x+z)⁻¹*(x+z)⁻¹) ≤ x := by
    rw [← mul_inv, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    gcongr <;> linarith
  linarith only [mul_le_mul_of_nonneg_left h1 hp.le, h2,
    mul_le_mul_of_nonneg_left h3 (sq_nonneg p)]

variable {ι : Type*} [Fintype ι] {K : Matrix ι ι ℝ} {δ s p z : ℝ}

/-- Entrywise counterpart to `spectral_center`, with the same free
test parameter p. -/
theorem entry_center (hs : 0 < s) (hp : 0 < p) (hz : 0 < z)
    (hK : K.PosSemidef) (hdiag : ∀ i, K i i ≤ δ) (hoff : ∀ i j, i ≠ j → K i j ≤ s) :
    let m : ℝ := Fintype.card ι
    2*p*frobSq K ≤ 2*p*(m*s)^2 + s * (K.trace + m*z)^2 + m^2*(p^2*s^3 / z^2) +
      (2*p*δ + (δ+z)^2 + p^2)*K.trace := by
  classical
  let b := fun i => K i i + z
  let c := 2*p*δ + (δ+z)^2 + p^2
  have hb (i) : z ≤ b i := le_add_of_nonneg_left hK.diag_nonneg
  have hbp (i) : 0 < b i := hz.trans_le (hb i)
  have hsum : ∑ i, ∑ j, (2*p*K i j^2 + K i j*(b i*b j) +
      p^2 * (K i j*(K i j*K i j) * ((b i)⁻¹*(b j)⁻¹))) ≤
      ∑ i, ∑ j, (2*p*s^2 + s*(b i*b j) + p^2*s^3 / z^2 +
        if i = j then c*K i i else 0) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    by_cases h : i = j
    · subst j
      rw [if_pos rfl]
      apply (diagonal_entry hK.diag_nonneg (hdiag i) hp hz).trans
      have hi := hbp i
      exact le_add_of_nonneg_left (by positivity)
    · rw [if_neg h, add_zero]
      exact small_entry (hoff i j h) hs hp hz (hb i) (hb j)
  have h1 := sum_psd hK b
  have h3 := sum_psd (hK.hadamard (hK.hadamard hK)) (fun i => (b i)⁻¹)
  simp only [hadamard_apply] at h3
  have hbb : (∑ i, ∑ j, b i*b j) = (K.trace + Fintype.card ι * z)^2 := by
    have hbs : (∑ i, b i) = K.trace + Fintype.card ι * z := by
      simp [b, sum_add_distrib, Spectral.trace_sum]
    rw [← hbs, sq, sum_mul_sum]
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ,
    nsmul_eq_mul, ← Finset.mul_sum _ _ (2*p), ← Finset.mul_sum _ _ (p^2),
    ← Finset.mul_sum _ _ s, ← Finset.mul_sum _ _ c, hbb, ← Spectral.trace_sum] at hsum
  dsimp only
  unfold c at hsum
  unfold frobSq
  linarith only [hsum, h1, mul_nonneg (sq_nonneg p) h3]

end SC.Growth
