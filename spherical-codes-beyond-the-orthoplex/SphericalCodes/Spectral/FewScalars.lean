import SphericalCodes.Spectral.Block
import SphericalCodes.Spectral.Entry

/-! # Scalar estimates for the unpaired count

The positive and negative tails must be charged together. The interpolation
inequality below uses only the two bounds on their minimum.
-/

noncomputable section
namespace SC.Spectral
open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ}

theorem collision_lower (hQ : Q.IsHermitian) (h : ∀ i j, 0 ≤ Q i j) :
    2 * (Q * Q).trace - Fintype.card ι - (∑ i, ∑ j, Q i j ^ 4) ≤
      frobSq (Q * Q - 1) := by
  have hi := sum_le_sum (s := univ) fun i _ =>
    show 2 * (Q * Q) i i - 1 ≤ (Q * Q) i i ^ 2 by nlinarith [sq_nonneg ((Q * Q) i i - 1)]
  simp only [sum_sub_distrib, ← Finset.mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one] at hi
  rw [frobSq_sub_one, trace_sum]
  linarith only [hi, collision hQ h]

namespace Few
variable {C w n b p B D T R γ η M δ : ℝ}

/-- Interpolate the sum of two tail contributions using both caps on the minimum. -/
private theorem interpolate (hw : 0 ≤ w) (hw' : w ≤ C) (hd : 0 ≤ D) (hd' : D ≤ C) :
    C * (w ^ 4 + min w D * D ^ 3) ≤ w * (C ^ 4 + D ^ 4) := by
  have hc : 0 ≤ C := hw.trans hw'
  have hmin : C * min w D ≤ w * D + w * (C - w) := by
    linarith only [mul_le_mul_of_nonneg_left (min_le_right w D) hw,
      mul_le_mul_of_nonneg_left (min_le_left w D) (sub_nonneg.mpr hw')]
  linarith only [mul_le_mul_of_nonneg_right hmin (pow_nonneg hd 3),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hd' 3)
      (mul_nonneg hw (sub_nonneg.mpr hw')),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw hw' 2)
      (show 0 ≤ w ^ 2 * C by positivity)]

private theorem inflate (hw : 0 ≤ w) (hD : 0 ≤ D) (ha : 1 ≤ η)
    (hr : R ≤ η * D ^ 3) :
    w ^ 4 + min w (η * D) * R ≤ η ^ 2 * (w ^ 4 + min w D * D ^ 3) := by
  have ha' : 0 ≤ η := by linarith
  have hmin : min w (η * D) ≤ η * min w D := by
    rw [mul_min_of_nonneg _ _ ha']
    exact le_min ((min_le_left _ _).trans (le_mul_of_one_le_left hw ha)) (min_le_right _ _)
  linarith only [mul_le_mul_of_nonneg_left hr (le_min hw (mul_nonneg ha' hD)),
    mul_le_mul_of_nonneg_right hmin (mul_nonneg ha' (pow_nonneg hD 3)),
    mul_le_mul_of_nonneg_right (show 1 ≤ η ^ 2 by nlinarith) (pow_nonneg hw 4)]

theorem choose_tail (hg : 0 < γ) :
    ∃ M : ℝ, 2 < M ∧ ∀ C k B : ℝ, 0 ≤ C → 0 ≤ k → 0 ≤ B → C^3 - 2*k ≤ B^3 →
      (C^3 - 2*k)/(1 - 3/M^2) ≤ (1 + γ / 8) * min C B ^ 3 := by
  let M := 4 + 24/γ
  have hm : 4 ≤ M := le_add_of_nonneg_right (by positivity)
  have hm' : 0 < M := by linarith
  refine ⟨M, by linarith, fun C k B hc hk hb h => ?_⟩
  have hden : 0 < 1 - 3/M^2 := by
    rw [sub_pos, div_lt_one (by positivity : 0 < M ^ 2)]
    nlinarith
  have hs : 1 ≤ (1 + γ / 8) * (1 - 3/M^2) := by
    have he : M * γ = 4 * γ + 24 := by unfold M; field_simp
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ M * γ by positivity), he, hg]
  have hl : C^3 - 2*k ≤ min C B ^ 3 := by
    rcases le_total C B with h' | h'
    · rw [min_eq_left h']; linarith
    rw [min_eq_right h']; exact h
  rw [div_le_iff₀ hden]
  linarith only [hl, mul_le_mul_of_nonneg_right hs (show 0 ≤ min C B ^ 3 by positivity)]

theorem tail_total (hw : 1 ≤ w) (hw' : w ≤ C) (hc : C ≤ 2 * T ^ 2)
    (hn : 0 < n) (hb : 0 ≤ b) (hp : 0 ≤ p) (hwdef : w = 1 + b*p) (hcdef : C = 1 + n*p)
    (hB : 0 ≤ B) (hg : 0 < γ) (hpsi : C^4 + B^4 ≤ (1-γ) * n)
    (hr : R ≤ (1 + γ / 8) * min C B ^ 3) :
    let U := (1 + γ / 8) * min C B
    w^4 + min w U * R ≤ 64 * T^6 + (1 - γ/2) * b := by
  have hg' : γ ≤ 1 := by
    have h : 0 ≤ 1 - γ := nonneg_of_mul_nonneg_left (by
      exact (show 0 ≤ C^4 + B^4 by positivity).trans hpsi) hn
    linarith
  let a := 1 + γ/8
  have ha : 1 ≤ a := by unfold a; linarith
  have ha' : a ≤ 2 := by unfold a; linarith
  have h1 : a^2 * (1-γ) ≤ 1 - γ/2 := by
    unfold a
    nlinarith [mul_nonneg hg.le (sq_nonneg γ)]
  let D := min C B
  have hc' : 0 < C := by linarith
  have hw0 : 0 ≤ w := by linarith
  have hd : 0 ≤ D := le_min hc'.le hB
  have hD : D ≤ C := min_le_left _ _
  have h2 : a^2 * (C^4 + D^4) ≤ (1 - γ/2) * n := by
    have hD' := pow_le_pow_left₀ hd (show D ≤ B from min_le_right _ _) 4
    linarith only [mul_le_mul_of_nonneg_right h1 hn.le,
      mul_le_mul_of_nonneg_left (show C^4 + D^4 ≤ (1-γ) * n by linarith) (sq_nonneg a)]
  have h3 : a^2 * (C^4 + D^4) ≤ C * (64 * T^6) := by
    have h4 : a^2 ≤ 4 := by nlinarith
    linarith only [pow_le_pow_left₀ hd hD 4,
      mul_le_mul_of_nonneg_right h4 (show 0 ≤ C^4 + D^4 by positivity),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc'.le hc 3) hc'.le]
  have h4 : a^2 * (C^4 + D^4) * (b*p) ≤ C * ((1-γ/2)*b) := by
    have h5 : n*p ≤ C := by linarith
    linarith only [mul_le_mul_of_nonneg_right h2 (mul_nonneg hb hp),
      mul_le_mul_of_nonneg_right h5 (mul_nonneg (show 0 ≤ 1-γ/2 by linarith) hb)]
  dsimp only
  refine (inflate hw0 hd ha hr).trans ?_
  apply le_of_mul_le_mul_left _ hc'
  have hi := interpolate hw0 hw' hd hD
  linarith only [h3, h4, mul_le_mul_of_nonneg_left hi (sq_nonneg a),
    congrArg (fun x => a^2 * x * (C^4 + D^4)) hwdef]

end Few
end SC.Spectral
