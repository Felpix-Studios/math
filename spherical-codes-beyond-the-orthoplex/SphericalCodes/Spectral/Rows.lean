import SphericalCodes.Spectral.Shift

/-! # Concentration of a row on one entry

We keep an arbitrary upper bound for the largest squared entry of each row.
This lets estimates for a full shift be used on any principal block.
-/

noncomputable section
namespace SC.Spectral
open Matrix Finset
variable {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ}

def frobSq (A : Matrix ι ι ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

theorem frobSq_nn (A : Matrix ι ι ℝ) : 0 ≤ frobSq A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype ι] in
theorem symm_apply (hQ : Q.IsHermitian) (i j : ι) : Q j i = Q i j :=
  hQ.apply i j

theorem sq_diag (hQ : Q.IsHermitian) (i : ι) : (Q * Q) i i = ∑ j, Q i j ^ 2 := by
  rw [mul_apply]
  exact sum_congr rfl fun j _ => by rw [symm_apply hQ i j, sq]

theorem sq_diag_nn (hQ : Q.IsHermitian) (i : ι) : 0 ≤ (Q * Q) i i := by
  rw [sq_diag hQ]
  exact sum_nonneg fun j _ => sq_nonneg _

theorem trace_mul_self (hQ : Q.IsHermitian) : (Q * Q).trace = frobSq Q :=
  sum_congr rfl fun i _ => sq_diag hQ i

theorem sq_hermitian (hQ : Q.IsHermitian) : (Q * Q).IsHermitian := by
  simpa only [hQ.eq] using isHermitian_conjTranspose_mul_self Q

theorem trace_sum (A : Matrix ι ι ℝ) : A.trace = ∑ i, A i i := rfl

variable [DecidableEq ι]

private theorem offdiag (A : ι → ι → ℝ) :
    (∑ i, ∑ j, if i = j then 0 else A i j) = (∑ i, ∑ j, A i j) - ∑ i, A i i := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← show (∑ j, if i = j then A i j else 0) = A i i by simp, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by split <;> simp

/-- The collision estimate. The diagonal terms are removed on both sides. -/
theorem collision (hQ : Q.IsHermitian) (h : ∀ i j, 0 ≤ Q i j) :
    (∑ i, (Q * Q) i i ^ 2) - (∑ i, ∑ j, Q i j ^ 4) ≤
      frobSq (Q * Q) - ∑ i, (Q * Q) i i ^ 2 := by
  let A (j l : ι) := ∑ i, (Q j i * Q i l) ^ 2
  have hA : (∑ j, ∑ l, A j l) = ∑ i, (Q * Q) i i ^ 2 := by
    unfold A
    rw [show (∑ j, ∑ l, ∑ i, (Q j i * Q i l) ^ 2) =
        ∑ j, ∑ i, ∑ l, (Q j i * Q i l) ^ 2 from
      sum_congr rfl fun _ _ => sum_comm, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sq_diag hQ, sq, sum_mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by
      rw [symm_apply hQ i j, mul_pow]
  have hd : (∑ j, A j j) = ∑ j, ∑ i, Q j i ^ 4 := by
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [symm_apply hQ j i]; ring
  rw [← hA, ← hd, ← offdiag, hA]
  unfold frobSq
  rw [← offdiag (fun j l => (Q * Q) j l ^ 2)]
  refine sum_le_sum fun j _ => sum_le_sum fun l _ => ?_
  split
  · exact le_rfl
  simp only [A, mul_apply]
  exact sum_sq_le_sq_sum_of_nonneg fun i _ => mul_nonneg (h j i) (h i l)

omit [DecidableEq ι] in
theorem row_max (hQ : Q.IsHermitian) (r : ι → ℝ) (hr : ∀ i j, Q i j ^ 2 ≤ r i) :
    (∑ i, (Q * Q) i i * ((Q * Q) i i - r i)) ≤
      (∑ i, (Q * Q) i i ^ 2) - (∑ i, ∑ j, Q i j ^ 4) := by
  rw [← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sub, ← sq, sq_diag hQ, sum_mul]
  exact sub_le_sub_left (sum_le_sum fun j _ => by
    simpa only [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq (Q i j ^ 2)] using
      mul_le_mul_of_nonneg_left (hr i j) (sq_nonneg (Q i j))) _

theorem frobSq_sub_one (A : Matrix ι ι ℝ) :
    frobSq (A - 1) = frobSq A - 2 * A.trace + Fintype.card ι := by
  have hs : (∑ _ : ι, (1 : ℝ)) = Fintype.card ι := by simp
  rw [← hs, trace_sum, mul_sum]
  unfold frobSq
  rw [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ j, (A i j ^ 2 + if i = j then 1 - 2 * A i j else 0) := by
      refine sum_congr rfl fun j _ => ?_
      simp only [Matrix.sub_apply, one_apply]
      split <;> ring
    _ = _ := by rw [sum_add_distrib]; simp; ring

theorem row_concentration (hQ : Q.IsHermitian) (h : ∀ i j, 0 ≤ Q i j)
    (r : ι → ℝ) (hr : ∀ i j, Q i j ^ 2 ≤ r i) (h0 : ∀ i, 0 ≤ r i) :
    (∑ i, ((Q * Q) i i - r i)) ≤ 2 * frobSq (Q * Q - 1) := by
  let u (i : ι) := min (r i) ((Q * Q) i i)
  suffices (∑ i, ((Q * Q) i i - u i)) ≤ 2 * frobSq (Q * Q - 1) from
    (sum_le_sum fun i _ => sub_le_sub_left (min_le_left (r i) ((Q * Q) i i)) _).trans this
  have hu (i j : ι) : Q i j ^ 2 ≤ u i := le_min (hr i j) (by
    rw [sq_diag hQ]
    exact single_le_sum (f := fun j => Q i j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j))
  have hq := (row_max hQ u hu).trans (collision hQ h)
  have hrow (i : ι) : (Q * Q) i i - u i ≤
      2 * ((Q * Q) i i * ((Q * Q) i i - u i)) + 2 * ((Q * Q) i i ^ 2) -
        4 * (Q * Q) i i + 2 := by
    have hu0 : 0 ≤ u i := le_min (h0 i) (sq_diag_nn hQ i)
    have hu1 : u i ≤ (Q * Q) i i := min_le_right _ _
    by_cases hi : (Q * Q) i i ≤ 1 / 2
    · nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hi)]
    · nlinarith [sq_nonneg ((Q * Q) i i - 1),
        mul_nonneg (sub_nonneg.mpr (le_of_not_ge hi)) (sub_nonneg.mpr hu1)]
  have hs := sum_le_sum (s := univ) fun i _ => hrow i
  simp only [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, sum_const, card_univ,
    nsmul_eq_mul] at hs
  rw [frobSq_sub_one, trace_sum, sum_sub_distrib]
  linarith only [hs, hq]

/-- Keeping the sign of the trace error saves a factor of almost two. -/
theorem normalized_rows (hQ : Q.IsHermitian) (h : ∀ i j, 0 ≤ Q i j)
    (r : ι → ℝ) (hr : ∀ i j, Q i j ^ 2 ≤ r i) (h0 : ∀ i, 0 ≤ r i)
    (h1 : ∀ i, r i ≤ 1) (htr : (Fintype.card ι : ℝ) ≤ (Q * Q).trace) :
    (∑ i, (1 - r i)) ≤ (8 / 7 : ℝ) * frobSq (Q * Q - 1) := by
  have hq := (row_max hQ r hr).trans (collision hQ h)
  have hrow (i : ι) : (7 / 8 : ℝ) * (1 - r i) ≤
      (Q * Q) i i * ((Q * Q) i i - r i) + (Q * Q) i i ^ 2 -
        3 * (Q * Q) i i + 2 := by
    nlinarith [mul_nonneg (h0 i) (sub_nonneg.mpr (h1 i)),
      sq_nonneg (4 * ((Q * Q) i i - 1) + 1 - r i)]
  have hs := sum_le_sum (s := univ) fun i _ => hrow i
  simp only [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, sum_const, card_univ,
    nsmul_eq_mul, mul_one] at hs
  rw [frobSq_sub_one, trace_sum, sum_sub_distrib]
  rw [trace_sum] at htr
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
  linarith only [hs, hq, htr]

variable {G : Matrix ι ι ℝ} {s : ℝ}

omit [Fintype ι] in
/-- Bound on an arbitrary entry, whether or not a partner lies in this block. -/
theorem entry_le (hs' : s < 1) (hdiag : ∀ i, G i i = 1)
    (e : ι → ℝ) (he : ∀ i j, i ≠ j → e i ≤ 1 + G i j) (he' : ∀ i, e i ≤ 1 + s)
    (i j : ι) : shift s G i j ≤ (1 + s - e i) / (1 - s) := by
  by_cases hij : i = j
  · subst j
    rw [shift_diag hs' hdiag]
    exact div_nonneg (sub_nonneg.mpr (he' i)) (sub_nonneg.mpr hs'.le)
  rw [shift_offdiag s G hij]
  exact div_le_div_of_nonneg_right (by linarith [he i j hij]) (sub_nonneg.mpr hs'.le)

/-- Defect estimate for a principal block. -/
theorem defect (hs : 0 < s) (hs' : s < 1) (hpos : G.PosSemidef)
    (hdiag : ∀ i, G i i = 1) (hceil : ∀ i j, i ≠ j → G i j ≤ s)
    (e : ι → ℝ) (he0 : ∀ i, 0 ≤ e i) (he : ∀ i j, i ≠ j → e i ≤ 1 + G i j)
    (he' : ∀ i, e i ≤ 1 + s) :
    (∑ i, e i) ≤ Fintype.card ι * (1 + 2 * (s / (1-s))) ^ 2 -
      (shift s G * shift s G).trace + 2 * frobSq (shift s G * shift s G - 1) := by
  let r (i : ι) := ((1 + s - e i) / (1 - s)) ^ 2
  have hn := shift_nonneg hs' hdiag hceil
  have hr (i j : ι) : shift s G i j ^ 2 ≤ r i :=
    pow_le_pow_left₀ (hn i j) (entry_le hs' hdiag e he he' i j) _
  have hrow := row_concentration (shift_h s G hpos) hn r hr (fun _ => sq_nonneg _)
  have hscalar (i : ι) : e i ≤ (1 + 2 * (s / (1 - s))) ^ 2 - r i := by
    have ht : 0 < 1 - s := sub_pos.mpr hs'
    unfold r
    field_simp
    nlinarith [mul_nonneg (he0 i) (sub_nonneg.mpr (he' i)),
      mul_nonneg (he0 i) (show 0 ≤ 3 * s - s ^ 2 by nlinarith)]
  have hsum := sum_le_sum (s := univ) fun i _ => hscalar i
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at hsum
  rw [sum_sub_distrib] at hrow
  rw [trace_sum]
  linarith only [hsum, hrow]

end SC.Spectral
