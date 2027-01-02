import GraphSphericity.Loss.Scalar

/-! # Collisions and the two simultaneous lower bounds for each row -/
noncomputable section
namespace GS.Loss
open GS.Odd Finset Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}

omit [DecidableEq ι] in
private lemma diagonal (hs : P.IsSymm) (i : ι) :
    (P * P) i i = ∑ j, P i j ^ 2 := by
  rw [mul_apply]
  exact sum_congr rfl fun j _ => by rw [hs.apply i j,sq]

private lemma offdiag (a : ι → ι → ℝ) :
    (∑ i, ∑ j, if i = j then 0 else a i j) = (∑ i, ∑ j, a i j) - ∑ i, a i i := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← show (∑ j, if i = j then a i j else 0) = a i i by simp, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by split <;> simp

/-- The off-diagonal squares of P² dominate the cross products in the rows of P. -/
theorem collision (hs : P.IsSymm) (h0 : ∀ i j, 0 ≤ P i j) :
    (∑ i, ((P*P) i i ^ 2 - ∑ j, P i j ^ 4)) ≤
      ∑ j, ∑ k, if j = k then 0 else (P*P) j k ^ 2 := by
  let a (j k : ι) := ∑ i, (P j i * P i k) ^ 2
  have ha : (∑ j, ∑ k, a j k) = ∑ i, (P*P) i i ^ 2 := by
    unfold a
    rw [show (∑ j, ∑ k, ∑ i, (P j i * P i k)^2) =
        ∑ j, ∑ i, ∑ k, (P j i * P i k)^2 from sum_congr rfl fun _ _ => sum_comm, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [diagonal hs,sq,sum_mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [hs.apply i j,mul_pow]
  have hd : (∑ j, a j j) = ∑ j, ∑ i, P j i ^ 4 :=
    sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [hs.apply j i]; ring
  rw [sum_sub_distrib,← ha,← hd,← offdiag]
  refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
  split
  · exact le_rfl
  · rw [mul_apply]
    exact sum_sq_le_sq_sum_of_nonneg fun i _ => mul_nonneg (h0 j i) (h0 i k)

def row (p : ℝ) (P : Matrix ι ι ℝ) (i : ι) :=
  let h := (P*P) i i
  (h-1)^2 - ν p*(h-1) + (h^2 - ∑ j, P i j ^ 4)

/-- A lower bound with the collision sum still intact, before minimizing in h. -/
theorem row_total (p : ℝ) (hs : P.IsSymm) (h0 : ∀ i j, 0 ≤ P i j) :
    (∑ i, row p P i) ≤ quartic p P := by
  have hq : (P * P - 1).IsSymm := by
    rw [IsSymm,transpose_sub,transpose_mul,hs.eq,transpose_one]
  have he (i : ι) :
      ((P*P-1)*(P*P-1)) i i =
        ((P*P) i i - 1)^2 + ∑ j, if i = j then 0 else (P*P) i j ^ 2 := by
    rw [diagonal hq,← show (∑ j, if i = j then ((P*P) i j - 1)^2 else 0) =
      ((P*P) i i - 1)^2 by simp,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [Matrix.sub_apply,one_apply]
    split <;> simp
  unfold row quartic
  rw [trace_sub,trace_smul,smul_eq_mul]
  simp only [trace,diag_apply,he,sum_add_distrib,Matrix.sub_apply,one_apply_eq]
  rw [sum_sub_distrib,← Finset.mul_sum]
  linarith only [collision hs h0]

omit [DecidableEq ι] in
/-- A cap on every entry of a row gives the first of the two quadratics. -/
lemma row_cap (hs : P.IsSymm) (i : ι) (r : ℝ) (hr : ∀ j, P i j ^ 2 ≤ r) :
    (P*P) i i * ((P*P) i i - r) ≤ (P*P) i i ^ 2 - ∑ j, P i j ^ 4 := by
  rw [mul_sub,← sq,diagonal hs,sum_mul]
  exact sub_le_sub_left (sum_le_sum fun j _ => by
    simpa only [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq (P i j ^ 2)] using
      mul_le_mul_of_nonneg_left (hr j) (sq_nonneg (P i j))) _

/-- Retaining the terms involving one chosen column gives the other quadratic. -/
lemma row_column (hs : P.IsSymm) (i j : ι) :
    2 * P i j ^ 2 * ((P*P) i i - P i j ^ 2) ≤ (P*P) i i ^ 2 - ∑ k, P i k ^ 4 := by
  have hu := sum_sq_le_sq_sum_of_nonneg (s := univ.erase j)
    (f := fun k => P i k ^ 2) (fun k _ => sq_nonneg _)
  simp only [← pow_mul] at hu
  rw [diagonal hs,← add_sum_erase _ _ (mem_univ j),← add_sum_erase _ (fun k => P i k ^ 4)
    (mem_univ j)]
  linarith only [hu]

omit [DecidableEq ι] in
lemma row_zero (p : ℝ) (hs : P.IsSymm) (i : ι) (r : ℝ) (hr : ∀ j, P i j ^ 2 ≤ r) :
    φ₀ p r ≤ row p P i := by
  have hu := row_cap hs i r hr
  unfold φ₀ row A
  linarith only [hu,sq_nonneg (4*(P*P) i i - (2+ν p+r))]

/-- The row cost displayed before Lemma 4.1. The selector t picks a maximum in each row. -/
theorem row_cost (p : ℝ) (hs : P.IsSymm) (h0 : ∀ i j, 0 ≤ P i j)
    (t : ι → ι) (hr : ∀ i j, P i j ^ 2 ≤ P i (t i) ^ 2) :
    (∑ i, let h := (P*P) i i
          let r := P i (t i) ^ 2
          (h-1)^2 - ν p*(h-1) + max h (2*r) * (h-r)) ≤ quartic p P := by
  refine le_trans (sum_le_sum fun i _ => ?_) (row_total p hs h0)
  have hn : P i (t i) ^ 2 ≤ (P*P) i i := by
    rw [diagonal hs]
    exact single_le_sum (f := fun j => P i j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)
  dsimp only
  rw [max_mul_of_nonneg _ _ (sub_nonneg.mpr hn)]
  exact add_le_add le_rfl (max_le (row_cap hs i _ (hr i)) (row_column hs i (t i)))

theorem row_both (p : ℝ) (hs : P.IsSymm) (i j : ι)
    (hr : ∀ k, P i k ^ 2 ≤ P i j ^ 2) :
    max (φ₀ p (P i j ^ 2)) (φ₁ p (P i j ^ 2)) ≤ row p P i :=
  (row_quadratics _ _ _).trans
    (add_le_add le_rfl (max_le (row_cap hs i _ hr) (row_column hs i j)))

end GS.Loss
