import SphericalCodes.Rigidity.Matching
import EndStatement

/-!
# Stability after matching

Here we make the asymptotic constants explicit. The same argument as for
the exact cutoff applies with r = 4s.
-/
noncomputable section
namespace SC.Rigidity
open scoped InnerProductSpace
open Finset EndStatement
variable {d : ℕ}

namespace Pair
variable (p : Pair d)

lemma Ξ_upper : p.Ξ ≤ m d ^ 2 * p.τ := by
  unfold Ξ
  linarith only [mul_nonneg (show 0 ≤ m d from zero_le_one.trans (m_ge d)) p.ht]

lemma stable (hd : (10:ℝ)^15 ≤ m d) (hτ : m d * p.τ ≤ 1 / 10^15)
    (hr : m d * p.r ≤ 4) (hB : p.B ≤ 101) :
    (∀ i, p.Δ i ≤ 2000000000 * p.τ) ∧
    p.B ≤ (1/2 + 2000000000 / m d) * p.Ξ ∧
    mass p.E ≤ 2000000000 * m d ^ 2 * p.τ := by
  have hm : 0 < m d := by linarith
  have hsmall : p.r * p.B₀ ≤ 0.0000205 := by
    have hr1 : p.r ≤ 4 / 10^15 := by
      linarith only [hr, mul_le_mul_of_nonneg_right hd p.r_pos.le]
    have hr2 : p.r * p.Ξ ≤ 4 / 10^15 := by
      linarith only [hτ, mul_le_mul_of_nonneg_left p.Ξ_upper p.r_pos.le,
        mul_le_mul_of_nonneg_right hr (mul_nonneg hm.le p.ht)]
    rw [B₀, mul_add]
    linarith only [hr2, mul_le_mul_of_nonneg_left hB p.r_pos.le, hr1]
  obtain ⟨L,hL⟩ := p.exists_L hsmall
  have hdiff : p.B - p.Ξ / 2 ≤ 5 * m d * p.τ + 700000 * p.r * p.B₀ := by
    rcases le_total 0 (p.B - p.Ξ / 2) with h | h
    · linarith only [p.total hsmall hL, mul_le_mul_of_nonneg_right p.w_low h,
        mul_nonneg hm.le p.ht, mul_nonneg p.r_pos.le p.B₀_nn]
    · linarith only [h, mul_nonneg hm.le p.ht, mul_nonneg p.r_pos.le p.B₀_nn]
  have hξ : m d ^ 2 * p.τ ≤ 2 * p.Ξ := by
    unfold Ξ
    linarith only [mul_le_mul_of_nonneg_right (show 2 ≤ m d by linarith)
      (mul_nonneg hm.le p.ht)]
  have h1 : m d * (p.B - p.Ξ / 2) ≤ 10 * p.Ξ + 2800000 * p.B₀ := by
    linarith only [hξ, mul_le_mul_of_nonneg_left hdiff hm.le, mul_le_mul_of_nonneg_right hr p.B₀_nn]
  have h2 : p.B ≤ p.Ξ := by
    by_contra! h
    have h3 : 0 ≤ p.B - p.Ξ / 2 := by linarith [p.Ξ_nn]
    unfold B₀ at h1
    linarith only [h1, mul_le_mul_of_nonneg_right hd h3, p.Ξ_nn, h]
  have h3 : p.B₀ ≤ 2 * p.Ξ := by rw [B₀]; linarith
  refine ⟨?_,?_,?_⟩
  · have h4 : p.r ^ 2 * p.B₀ ≤ 32 * p.τ := by
      linarith only [mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left p.Ξ_upper
        (by norm_num))) (sq_nonneg p.r), mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg hm.le p.r_pos.le) hr 2) p.ht]
    intro i
    linarith only [p.pointwise hsmall hL i, h4, p.ht]
  · rw [add_mul, ← sub_le_iff_le_add', div_mul_eq_mul_div (2000000000:ℝ), le_div_iff₀ hm]
    linarith only [h1, h3, p.Ξ_nn]
  · linarith only [p.E_mass, h3, p.Ξ_upper, p.Ξ_nn]

end Pair

/-- Quantitative stability at the first even excess, given a perfect matching. -/
theorem stability (X Y : Idx d → Space d) (τ : ℝ) (hd : 10^15 ≤ d)
    (ht : 0 ≤ τ) (hmt : τ ≤ 1 / 10^15 / ((d:ℝ)+1))
    (hX : ∀ i, ⟪X i,X i⟫_ℝ = 1) (hY : ∀ i, ⟪Y i,Y i⟫_ℝ = 1)
    (hXX : ∀ i j, i ≠ j → ⟪X i,X j⟫_ℝ ≤ 1 / ((d:ℝ)+2) + τ)
    (hYY : ∀ i j, i ≠ j → ⟪Y i,Y j⟫_ℝ ≤ 1 / ((d:ℝ)+2) + τ)
    (hXY : ∀ i j, i ≠ j → ⟪X i,Y j⟫_ℝ ≤ 1 / ((d:ℝ)+2) + τ)
    (hpair : ∀ i, 1 + ⟪X i,Y i⟫_ℝ ≤ 2048 * (1 / ((d:ℝ)+2)))
    (hsum : (∑ i, (1 + ⟪X i,Y i⟫_ℝ)) ≤ 200) :
    ∃ flip : Idx d → Bool,
      let A := fun i => if flip i then Y i else X i
      let B := fun i => if flip i then X i else Y i
      let m : ℝ := d + 1
      let s : ℝ := 1 / ((d:ℝ)+2)
      let Δ := fun i => (1 + ⟪A i,B i⟫_ℝ) / 2 - s
      (∀ i, Δ i ≤ 2000000000 * τ) ∧
      (∑ i, |Δ i|) ≤ (1/2 + 2000000000 / m) * (m * d * τ) ∧
      (∑ i, ∑ j, |⟪A i,B j⟫_ℝ - s + (if i = j then m * s else 0)|) ≤
        2000000000 * m^2 * τ := by
  have hd' : (10:ℝ)^15 ≤ d := by exact_mod_cast hd
  have hm : 0 < m d := by unfold m; positivity
  have hm' : (10:ℝ)^15 ≤ m d := by unfold m; linarith
  have ht' : m d * τ ≤ 1 / 10^15 := by
    rw [mul_comm]
    exact (le_div_iff₀ hm).mp hmt
  have hr : 4 * s d ≤ 0.000001 := by
    rw [s, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  have he (i : Idx d) : 1 + ⟪X i,Y i⟫_ℝ ≤ 512 * (4 * s d) := by
    unfold s; linarith only [hpair i]
  obtain ⟨f,p,hpx,hpy,hpt,hpr,he'⟩ := matched X Y τ (4 * s d) ht
    (by linarith only [ht']) (by linarith [s_pos d]) hr hX hY hXX hYY hXY he
  have hB : p.B ≤ 101 := by linarith only [p.B_upper he', hsum]
  have hmr : m d * p.r ≤ 4 := by
    rw [hpr, mul_left_comm, ms, w]
    linarith [s_pos d]
  have h := p.stable hm' (by rw [hpt]; exact ht') hmr hB
  refine ⟨f,?_⟩
  simp only [Pair.B, Pair.Δ, Pair.e_eq, Pair.Ξ, mass, Pair.E,
    Matrix.of_apply, hpt, hpx, hpy, ← ms, m, add_sub_cancel_right, s] at h
  exact h

end SC.Rigidity
