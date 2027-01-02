import SphericalCodes.Rigidity.Basic

/-!
# A finite circle average

Eight directions suffice for the numerical constants of the circle
lemma. Their integer coordinate pairs have length at least 1000 and
the sum of the absolute projections is at most 5130 times the radius.
-/
noncomputable section
namespace SC.Rigidity.Directions
open scoped InnerProductSpace
open Finset

private lemma abs_pair (x y : ℝ) : |x+y| + |x-y| ≤ 2 * max |x| |y| := by
  have hx := le_max_left |x| |y|
  have hy := le_max_right |x| |y|
  rcases le_total 0 (x+y) with ha | ha <;> rcases le_total 0 (x-y) with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]
    linarith [le_abs_self x]
  · rw [abs_of_nonneg ha, abs_of_nonpos hb]
    linarith [le_abs_self y]
  · rw [abs_of_nonpos ha, abs_of_nonneg hb]
    linarith [neg_abs_le y]
  · rw [abs_of_nonpos ha, abs_of_nonpos hb]
    linarith [neg_abs_le x]

private lemma sector (x y : ℝ) (hx : 0 ≤ x) (_hy : 0 ≤ y) (h : y ≤ x) :
    1000*x + 1000*y + 2*max (708*x) (708*y) +
      2*max (924*x) (383*y) + 2*max (383*x) (924*y) ≤ 5130 * √(x^2+y^2) := by
  rw [max_eq_left (show 708*y ≤ 708*x by linarith),
      max_eq_left (show 383*y ≤ 924*x by linarith)]
  have hs := Real.sq_sqrt (show 0 ≤ x^2 + y^2 by positivity)
  rcases le_total (924*y) (383*x) with h' | h'
  · rw [max_eq_left h']
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hs, sq_nonneg (1000*x - 5030*y), sq_nonneg x, sq_nonneg y]
  · rw [max_eq_right h']
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hs, sq_nonneg (2848*x - 4264*y), sq_nonneg x, sq_nonneg y]

lemma eight (x y : ℝ) :
    |1000*x + 0*y| + |0*x + 1000*y| + |708*x + 708*y| + |708*x + -708*y| +
    |924*x + 383*y| + |924*x + -383*y| + |383*x + 924*y| + |383*x + -924*y| ≤
      5130 * √(x^2+y^2) := by
  have h0 : 1000*|x| + 1000*|y| + 2*max (708*|x|) (708*|y|) +
      2*max (924*|x|) (383*|y|) + 2*max (383*|x|) (924*|y|) ≤
      5130 * √(x^2+y^2) := by
    rcases le_total |y| |x| with h | h
    · simpa only [sq_abs] using sector _ _ (abs_nonneg _) (abs_nonneg _) h
    · have h' := sector _ _ (abs_nonneg _) (abs_nonneg _) h
      rw [max_comm, max_comm (924*|y|), max_comm (383*|y|), sq_abs, sq_abs,
        add_comm (y^2)] at h'
      linarith only [h']
  have h1 := abs_pair (708*x) (708*y)
  have h2 := abs_pair (924*x) (383*y)
  have h3 := abs_pair (383*x) (924*y)
  norm_num only [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 708),
    abs_of_pos (by norm_num : (0:ℝ) < 924), abs_of_pos (by norm_num : (0:ℝ) < 383),
    abs_of_pos (by norm_num : (0:ℝ) < 1000), zero_mul, zero_add, add_zero, neg_mul,
    ← sub_eq_add_neg] at h1 h2 h3 ⊢
  linarith only [h0,h1,h2,h3]

variable {n : ℕ}

lemma choose_direction (x y t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) :
    ∃ a b : ℝ, 1000000 ≤ a^2 + b^2 ∧
    8 * (∑ i, |a * x i + b * y i| * t i) ≤
      5130 * ∑ i, √((x i)^2+(y i)^2) * t i := by
  have h := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_right (eight (x i) (y i)) (ht i)
  simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum] at h
  by_contra! hbad
  have h1 := hbad 1000 0 (by norm_num)
  have h2 := hbad 0 1000 (by norm_num)
  have h3 := hbad 708 708 (by norm_num)
  have h4 := hbad 708 (-708) (by norm_num)
  have h5 := hbad 924 383 (by norm_num)
  have h6 := hbad 924 (-383) (by norm_num)
  have h7 := hbad 383 924 (by norm_num)
  have h8 := hbad 383 (-924) (by norm_num)
  linarith only [h,h1,h2,h3,h4,h5,h6,h7,h8]

lemma weighted (x y : Fin n → ℝ) (β : Fin n → ℝ)
    (hx : (∑ i, (x i)^2) = 1) (hy : (∑ i, (y i)^2) = 1)
    (hβ : ∀ i, 0 < β i) (σ : ℝ) (hσ : 0 < σ)
    (h : σ * (∑ i, 1 / β i) ≤ 1.001) :
    ∃ a b : ℝ, 1000000 ≤ a^2 + b^2 ∧
      1.21 * σ * (∑ i, |(a * x i + b * y i) / √(β i)|)^2 ≤ 1000000 := by
  let t := fun i => 1 / √(β i)
  obtain ⟨a,b,hn,hl⟩ := choose_direction x y t
    (fun i => by unfold t; positivity)
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun i => √((x i)^2+(y i)^2)) t
  have ht (i : Fin n) : t i ^ 2 = 1 / β i := by
    rw [show t i = _ from rfl, div_pow, one_pow, Real.sq_sqrt (hβ i).le]
  have hs (i : Fin n) : √((x i)^2+(y i)^2)^2 = (x i)^2+(y i)^2 :=
    Real.sq_sqrt (by positivity)
  simp only [hs, ht, sum_add_distrib, hx, hy] at hc
  have hab (i : Fin n) : |(a * x i + b * y i) / √(β i)| =
      |a * x i + b * y i| * t i := by
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    unfold t
    ring
  have hn' : 0 ≤ 8 * (∑ i, |a * x i + b * y i| * t i) := by
    unfold t; positivity
  refine ⟨a,b,hn,?_⟩
  simp only [hab]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn' hl 2) hσ.le,
    mul_le_mul_of_nonneg_left hc hσ.le, h]

end SC.Rigidity.Directions
