import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-!
# The weighted projection test

Section 10. The test matrix is the sum of a diagonally scaled Schur
square and a rank-one matrix. Its two diagonal scalings are reciprocal
on the nonzero rows of the projection. Zero rows need no separate
submatrix or nondegeneracy hypothesis.
-/

noncomputable section
namespace SC.Growth

open Finset Matrix Real

variable {ι : Type*} [Fintype ι]

/-- Quadratic form of a real positive semidefinite matrix, expanded. -/
lemma sum_psd {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (u : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, M i j * (u i * u j) := by
  have h := hM.dotProduct_mulVec_nonneg u
  simpa only [dotProduct, mulVec, Pi.star_apply, star_trivial, mul_sum,
    mul_left_comm (u _) (M _ _) (u _)] using h

/-- The two elementary identities for the rows of an orthogonal projection. -/
structure Projector (X : Matrix ι ι ℝ) : Prop where
  herm : X.IsHermitian
  idem : X * X = X

namespace Projector

variable {X : Matrix ι ι ℝ} (hX : Projector X)
include hX

lemma symm (i j : ι) : X j i = X i j := by
  simpa using hX.herm.apply i j

lemma psd : X.PosSemidef := by
  have h := posSemidef_self_mul_conjTranspose X
  rw [hX.herm.eq, hX.idem] at h
  exact h

lemma row (i : ι) : ∑ j, X i j ^ 2 = X i i := by
  calc
    _ = (X * X) i i := by simp only [mul_apply, sq, hX.symm i]
    _ = _ := by rw [hX.idem]

lemma diag_pos {i j : ι} (hij : X i j ≠ 0) : 0 < X i i := by
  rw [← hX.row]
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hij)
    (single_le_sum (f := fun k => X i k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j))

private lemma scaled_sum (u a : ι → ℝ) (hu : ∀ i, X i i * u i ^ 2 ≤ a i) :
    ∑ i, ∑ j, X i j ^ 2 * (u i * u j) ≤ ∑ i, a i := by
  have h : ∑ i, ∑ j, X i j ^ 2 * u i ^ 2 ≤ ∑ i, a i := by
    apply sum_le_sum
    intro i _
    rw [← sum_mul, hX.row]
    exact hu i
  have ht : ∑ i, ∑ j, X i j ^ 2 * u j ^ 2 ≤ ∑ i, a i := by
    rw [sum_comm]
    refine le_trans (le_of_eq ?_) h
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hX.symm i j]
  have hsum : ∑ i, ∑ j, X i j ^ 2 * (u i * u j) ≤
      ∑ i, ∑ j, (X i j ^ 2 * u i ^ 2 + X i j ^ 2 * u j ^ 2) / 2 := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    nlinarith only [mul_nonneg (sq_nonneg (X i j)) (sq_nonneg (u i - u j))]
  simp only [← sum_div, sum_add_distrib] at hsum
  linarith

end Projector

private lemma test_sum {H X : Matrix ι ι ℝ} {q r : ℝ} (hq : 0 < q)
    (hH : (Matrix.of (fun _ _ : ι => q) - H).PosSemidef)
    (hX : Projector X) (hr : X.trace = r)
    (u v a : ι → ℝ) (hu : ∀ i, X i i * u i ^ 2 ≤ a i)
    (hv : ∀ i, v i = √(X i i) * √(1 / a i)) (ha : ∀ i, 0 < a i) :
    ∑ i, ∑ j, H i j * (X i j ^ 2 * (u i * u j) + v i * v j) ≤
      q * (∑ i, a i) + q * r * (∑ i, 1 / a i) := by
  have hs := sum_psd (hH.hadamard (hX.psd.hadamard hX.psd)) u
  have ht := sum_psd hH v
  simp only [hadamard_apply, Matrix.sub_apply, of_apply, ← sq, mul_assoc, sub_mul,
    sum_sub_distrib, ← mul_sum _ _ q] at hs ht
  have hcs : (∑ i, v i) ^ 2 ≤ r * ∑ i, 1 / a i := by
    have hh := sum_mul_sq_le_sq_mul_sq univ (fun i => √(X i i)) (fun i => √(1 / a i))
    have hdi : ∀ i, 0 ≤ X i i := fun i => hX.psd.diag_nonneg
    have hi : ∀ i, 0 ≤ 1 / a i := fun i => (one_div_pos.mpr (ha i)).le
    simp only [← hv, Real.sq_sqrt (hdi _), Real.sq_sqrt (hi _)] at hh
    rw [← hr]
    exact hh
  have h1 : ∑ i, ∑ j, H i j * (X i j ^ 2 * (u i * u j)) ≤ q * ∑ i, a i := by
    exact (sub_nonneg.mp hs).trans (mul_le_mul_of_nonneg_left (hX.scaled_sum u a hu) hq.le)
  have h2 : ∑ i, ∑ j, H i j * (v i * v j) ≤ q * r * ∑ i, 1 / a i := by
    rw [mul_assoc q r]
    apply (sub_nonneg.mp ht).trans
    apply mul_le_mul_of_nonneg_left _ hq.le
    rw [sum_comm]
    simpa only [sq, sum_mul, mul_sum] using hcs
  simp only [mul_add, sum_add_distrib]
  exact add_le_add h1 h2

private lemma scale_choice {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    let v := √x * √(1 / a)
    x * v⁻¹ ^ 2 ≤ a ∧ v ^ 2 = x / a := by
  dsimp
  have hv : (√x * √(1 / a)) ^ 2 = x / a := by
    rw [mul_pow, Real.sq_sqrt hx, Real.sq_sqrt (one_div_pos.mpr ha).le]
    ring
  refine ⟨?_, hv⟩
  rw [inv_pow, hv, inv_div]
  rcases hx.eq_or_lt with hx0 | hx'
  · simpa [← hx0] using ha.le
  · exact le_of_eq (by field_simp)

private lemma weight_choice {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    let a := √q / √p
    p * a + q * (1 / a) = 2 * √(p * q) := by
  dsimp
  rw [Real.sqrt_mul hp.le]
  have hp' := Real.sqrt_pos.mpr hp
  have hq' := Real.sqrt_pos.mpr hq
  field_simp
  rw [Real.sq_sqrt hp.le, Real.sq_sqrt hq.le]
  ring

/-- A projection tested against a pointwise majorant, with separate
diagonal errors. The left hand side omits the diagonal. -/
lemma projection_majorant [DecidableEq ι] {H X : Matrix ι ι ℝ} {q r : ℝ} {e : ι → ℝ}
    (hq : 0 < q) (hr : 0 < r) (hX : Projector X) (htrace : X.trace = r)
    (hH : (Matrix.of (fun _ _ : ι => q) - H).PosSemidef)
    (he : ∀ i, 0 ≤ e i) (hdiag : ∀ i, -e i ≤ H i i)
    (hoff : ∀ i j, i ≠ j → 0 ≤ H i j) :
    ∑ i, ∑ j, (if i = j then 0 else H i j * |X i j|) ≤
      ∑ i, √((q + e i * X i i) * (q * r + e i * X i i)) := by
  let z := fun i => e i * X i i
  have hx : ∀ i, 0 ≤ X i i := fun _ => hX.psd.diag_nonneg
  have hz : ∀ i, 0 ≤ z i := fun i => mul_nonneg (he i) (hx i)
  have hp : ∀ i, 0 < q + z i := fun i => add_pos_of_pos_of_nonneg hq (hz i)
  have hp' : ∀ i, 0 < q * r + z i :=
    fun i => add_pos_of_pos_of_nonneg (mul_pos hq hr) (hz i)
  let a := fun i => √(q * r + z i) / √(q + z i)
  have ha : ∀ i, 0 < a i := fun i => div_pos (sqrt_pos.mpr (hp' i)) (sqrt_pos.mpr (hp i))
  let v := fun i => √(X i i) * √(1 / a i)
  let u := fun i => (v i)⁻¹
  have hu : ∀ i, X i i * u i ^ 2 ≤ a i := fun i => (scale_choice (hx i) (ha i)).1
  have hv : ∀ i, v i ^ 2 = X i i / a i := fun i => (scale_choice (hx i) (ha i)).2
  have huv : ∀ i, 0 < X i i → u i * v i = 1 := by
    intro i hi
    have hvp : 0 < v i := mul_pos (sqrt_pos.mpr hi) (sqrt_pos.mpr (one_div_pos.mpr (ha i)))
    exact inv_mul_cancel₀ hvp.ne'
  have ht := test_sum hq hH hX htrace u v a hu (fun _ => rfl) ha
  have hsum : ∑ i, ∑ j, 2 * (if i = j then 0 else H i j * |X i j|) ≤
      ∑ i, ∑ j, (H i j * (X i j ^ 2 * (u i * u j) + v i * v j) +
        if i = j then z i * (a i + 1 / a i) else 0) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · subst j
      simp only [↓reduceIte, mul_zero]
      have hm : X i i ^ 2 * (u i * u i) + v i * v i ≤ X i i * (a i + 1 / a i) := by
        rw [← sq, ← sq, hv]
        rw [div_eq_mul_inv, one_div]
        nlinarith only [mul_le_mul_of_nonneg_left (hu i) (hx i)]
      have hn : 0 ≤ X i i ^ 2 * (u i * u i) + v i * v i := by
        rw [← sq, ← sq]
        positivity
      unfold z
      nlinarith only [mul_le_mul_of_nonneg_left hm (he i),
        mul_le_mul_of_nonneg_right (hdiag i) hn]
    · simp only [hij, ↓reduceIte, add_zero]
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (hoff i j hij)
      by_cases hz' : X i j = 0
      · have hvi : 0 ≤ v i := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
        have hvj : 0 ≤ v j := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
        simpa [hz'] using mul_nonneg hvi hvj
      have hi := huv i (hX.diag_pos hz')
      have hj := huv j (hX.diag_pos (by rwa [hX.symm i j]))
      have hn : 0 ≤ (|X i j| * u i * u j - 1) ^ 2 * (v i * v j) := by
        have hvi : 0 ≤ v i := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
        have hvj : 0 ≤ v j := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
        positivity
      have heq : (|X i j| * u i * u j - 1) ^ 2 * (v i * v j) =
          (X i j ^ 2 * (u i * u j) - 2 * |X i j|) * ((u i * v i) * (u j * v j)) + v i * v j := by
        rw [← sq_abs (X i j)]
        ring
      rw [heq, hi, hj, mul_one, mul_one] at hn
      linarith only [hn]
  simp only [← mul_sum, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte] at hsum
  have hfinal : q * (∑ i, a i) + q * r * (∑ i, 1 / a i) +
      (∑ i, z i * (a i + 1 / a i)) =
      2 * ∑ i, √((q + z i) * (q * r + z i)) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hw : (q + z i) * a i + (q * r + z i) * (1 / a i) =
        2 * √((q + z i) * (q * r + z i)) := weight_choice (hp i) (hp' i)
    linarith
  change _ ≤ ∑ i, √((q + z i) * (q * r + z i))
  linarith only [hsum, ht, hfinal]

private lemma sqrt_majorant {q r z : ℝ} (hq : 0 < q) (hr : 1 ≤ r) (hz : 0 ≤ z) :
    √((q + z) * (q * r + z)) ≤ q * √r + z + 2 * √(q * r) * √z := by
  have hr' : 0 ≤ r := by linarith
  have hqr : q ≤ q * r := le_mul_of_one_le_right hq.le hr
  have haux : ∀ a : ℝ, 0 ≤ a → √(a + z) ≤ √a + √z := by
    intro a ha
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hz, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg z)]
  rw [Real.sqrt_mul (by positivity : 0 ≤ q + z)]
  apply le_trans (mul_le_mul (haux q hq.le) (haux _ (le_trans hq.le hqr))
    (sqrt_nonneg _) (by positivity))
  have hprod : √q * √(q * r) = q * √r := by
    rw [Real.sqrt_mul hq.le r, ← mul_assoc, mul_self_sqrt hq.le]
  nlinarith only [hprod, Real.sq_sqrt hz, mul_le_mul_of_nonneg_right
    (sqrt_le_sqrt hqr) (Real.sqrt_nonneg z)]

/-- The trace bound in the weighted rank argument. Here `δ` bounds
both the center diagonals and the absolute diagonal errors in `D`. -/
theorem projection_trace {D H X : Matrix ι ι ℝ} {q r δ : ℝ} {e : ι → ℝ}
    (hq : 0 < q) (hr : 1 ≤ r) (hX : Projector X) (htrace : X.trace = r)
    (hH : (Matrix.of (fun _ _ : ι => q) - H).PosSemidef)
    (he : ∀ i, 0 ≤ e i) (he' : ∀ i, e i ≤ δ) (hdiag : ∀ i, -e i ≤ H i i)
    (herr : ∀ i, |D i i| ≤ δ) (hoff : ∀ i j, i ≠ j → |D i j| ≤ H i j) :
    |(D * X).trace| ≤ q * Fintype.card ι * √r + (2 * δ + 2 * √(q * ∑ i, e i)) * r := by
  classical
  have hr' : 0 < r := by linarith
  have hx : ∀ i, 0 ≤ X i i := fun _ => hX.psd.diag_nonneg
  have hxs : ∑ i, X i i = r := htrace
  have ht : |(D * X).trace| ≤
      ∑ i, ∑ j, ((if i = j then 0 else H i j * |X i j|) +
        if i = j then δ * X i i else 0) := by
    simp only [trace, diag_apply, mul_apply]
    apply le_trans (abs_sum_le_sum_abs _ _)
    refine sum_le_sum fun i _ => le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun j _ => ?_)
    rw [abs_mul, hX.symm i j]
    by_cases h : i = j
    · subst j
      simp only [↓reduceIte, zero_add, abs_of_nonneg (hx i)]
      exact mul_le_mul_of_nonneg_right (herr i) (hx i)
    · simp only [h, ↓reduceIte, add_zero]
      exact mul_le_mul_of_nonneg_right (hoff i j h) (abs_nonneg _)
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, ← mul_sum _ _ δ, hxs] at ht
  have hm := projection_majorant hq hr' hX htrace hH he hdiag
    (fun i j hij => (abs_nonneg (D i j)).trans (hoff i j hij))
  have hz : ∑ i, e i * X i i ≤ δ * r := by
    rw [← hxs, mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (he' i) (hx i)
  have hcs : ∑ i, √(e i * X i i) ≤ √(∑ i, e i) * √r := by
    rw [← hxs]
    simp only [Real.sqrt_mul (he _)]
    exact Real.sum_sqrt_mul_sqrt_le _ he hx
  have hs := sum_le_sum (s := univ) fun i _ => sqrt_majorant hq hr (mul_nonneg (he i) (hx i))
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at hs
  have hh : 2 * √(q * r) * ∑ i, √(e i * X i i) ≤ 2 * √(q * ∑ i, e i) * r := by
    apply (mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * √(q * r))).trans
    rw [Real.sqrt_mul hq.le, Real.sqrt_mul hq.le]
    exact le_of_eq (by linear_combination 2 * √q * √(∑ i, e i) * Real.sq_sqrt hr'.le)
  linarith only [ht, hm, hs, hh, hz]

end SC.Growth
