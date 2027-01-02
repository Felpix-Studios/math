import SphericalCodes.Spectral.Cube
import SphericalCodes.Spectral.Unpaired

/-! # The normalized defect bound at excess two

The estimates allow a small increase of the signed ceiling for stability.
-/

noncomputable section
namespace SC.Spectral
open Matrix Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G Q : Matrix ι ι ℝ}

private theorem finite_moments (hQ : Q.IsHermitian) {d : ℕ}
    (hn : Fintype.card ι = 2*d+2) (hz : Q.trace = 0) (h : ∀ i j, 0 ≤ Q i j)
    (hd : #{i | hQ.eigenvalues i < 1} ≤ d) (h1 : #{i | 1 < hQ.eigenvalues i} ≤ 1)
    (hb : ∀ i, |hQ.eigenvalues i| ≤ 3.00001) :
    (Fintype.card ι : ℝ) + 9 ≤ (Q * Q).trace ∧ frobSq (Q * Q - 1) ≤ 128.1 := by
  obtain ⟨j,hj,_,ht⟩ := cube_top hQ hz hn hd h1 (by decide) h
  have h2 : 2 ≤ hQ.eigenvalues j := by
    norm_num at ht
    by_contra! he
    have hu := mul_lt_mul_of_pos_left (add_lt_add_left he 2) (sq_pos_of_pos (sub_pos.mpr hj))
    nlinarith [show (hQ.eigenvalues j - 1) ^ 2 ≤ 1 by nlinarith]
  constructor
  · have hsq := second_moment hQ hz hn hd j hj.le
    norm_num at hsq
    nlinarith
  have hc := cube_le hQ hz hn hd h1 (show (1 : ℝ) ≤ 3.00001 by norm_num)
    (fun i => (abs_le.mp (hb i)).2)
  norm_num at hc
  linarith only [fourth_moment hQ h1 (by norm_num : (1 : ℝ) ≤ 3.00001) hb,
    trace_pow_nn h 3, hc]

private theorem normalize_sq (A : Matrix ι ι ℝ) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (ht : (Fintype.card ι : ℝ) ≤ a * A.trace) :
    frobSq (a • A - 1) ≤ frobSq (A - 1) := by
  have hs : frobSq (a • A) = a ^ 2 * frobSq A := by
    simp [frobSq, mul_pow, mul_sum]
  calc
    _ ≤ a ^ 2 * frobSq (A - 1) := by
      rw [frobSq_sub_one, hs, trace_smul, smul_eq_mul, frobSq_sub_one]
      nlinarith only [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr ha'),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) (sq_nonneg (1 - a))]
    _ ≤ _ := mul_le_of_le_one_left (frobSq_nn _) (by nlinarith)

omit [DecidableEq ι] in
private theorem finite_scalars (d : ℕ) (s : ℝ) (hd : 1000000 ≤ d)
    (hn : Fintype.card ι = 2*d+2) (hs : 0 < s) (hds : ((d:ℝ)+2)*s ≤ 1.00000000001) :
    s ≤ 0.000001 ∧ 1 + Fintype.card ι * (s / (1 - s)) ≤ 3.00001 ∧
    Fintype.card ι * (1 + 2 * (s / (1 - s))) ^ 2 ≤ (Fintype.card ι : ℝ) + 9 := by
  have hd' : (1000000 : ℝ) ≤ d := by exact_mod_cast hd
  have hn' : (Fintype.card ι : ℝ) = 2 * d + 2 := by exact_mod_cast hn
  have ht : s ≤ 0.000001 := by
    linarith only [hds, mul_le_mul_of_nonneg_right hd' hs.le]
  have hu : 0 < 1 - s := by linarith
  have hp : s / (1 - s) ≤ 0.000002 := by rw [div_le_iff₀ hu]; linarith
  have hnp : Fintype.card ι * (s / (1 - s)) ≤ 2.00001 := by
    rw [hn', ← mul_div_assoc, div_le_iff₀ hu]
    linarith
  refine ⟨ht, by linarith, ?_⟩
  have hpp := div_pos hs hu
  linarith only [hnp, mul_le_mul_of_nonneg_right hnp hpp.le, hp]

theorem normalized (G : Matrix ι ι ℝ) (d : ℕ) (s : ℝ) (hd : 1000000 ≤ d)
    (hn : Fintype.card ι = 2*d+2) (hs : 0 < s) (hds : ((d:ℝ)+2)*s ≤ 1.00000000001)
    (hpos : G.PosSemidef) (hrank : G.rank ≤ d) (hdiag : ∀ i, G i i = 1)
    (hceil : ∀ i j, i ≠ j → G i j ≤ s) (ε : ι → ℝ) (he : ∀ i, 0 ≤ ε i)
    (he' : ∀ i j, i ≠ j → ε i ≤ 1 + G i j) (he'' : ∀ i, ε i ≤ 1 + s) :
    (∑ i, ε i * (2 - ε i / (1 + s))) ≤ 147 ∧ (∑ i, ε i) ≤ 147 := by
  obtain ⟨hs₀,hB,hc₀⟩ := finite_scalars d s hd hn hs hds
  have ht : s < 1 := by linarith
  have hh := shift_h s G hpos
  have hm := shift_nonneg ht hdiag hceil
  obtain ⟨htr,hF⟩ := finite_moments hh hn (trace_shift hdiag ht) hm
    ((shift_num_below hs ht hpos).trans hrank) (shift_num_above ht hpos)
    (fun i => (shift_abs_bound hs ht hpos hdiag hceil i).trans hB)
  let c := 1 + 2 * (s / (1 - s))
  let Z := shift s G
  let R := c⁻¹ • Z
  have hc : 1 ≤ c := le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (div_pos hs (sub_pos.mpr ht)).le)
  have hc' : 0 < c := by linarith
  have hR : R * R = (c⁻¹ ^ 2) • (Z * Z) := by
    rw [show R = c⁻¹ • Z by rfl, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
  have ht' : (Fintype.card ι : ℝ) ≤ c⁻¹ ^ 2 * (Z * Z).trace := by
    rw [inv_pow, le_inv_mul_iff₀ (pow_pos hc' _), mul_comm]
    exact hc₀.trans htr
  have htr' : (Fintype.card ι : ℝ) ≤ (R * R).trace := by
    rw [hR, trace_smul, smul_eq_mul]
    exact ht'
  have hF' : frobSq (R * R - 1) ≤ 128.1 := by
    rw [hR]
    refine (normalize_sq _ _ (sq_nonneg _) ?_ ht').trans hF
    exact pow_le_one₀ (inv_nonneg.mpr hc'.le) (inv_le_one_of_one_le₀ hc)
  have hposR : R.IsHermitian := hh.smul (IsSelfAdjoint.all _)
  have hnn (i j : ι) : 0 ≤ R i j := mul_nonneg (inv_nonneg.mpr hc'.le) (hm i j)
  let r (i : ι) := (1 - ε i / (1 + s)) ^ 2
  have he1 (i : ι) : ε i / (1 + s) ≤ 1 := (div_le_one (by positivity)).mpr (he'' i)
  have hr1 (i : ι) : r i ≤ 1 := by
    exact pow_le_one₀ (sub_nonneg.mpr (he1 i))
      (sub_le_self _ (div_nonneg (he i) (by positivity)))
  have hr (i j : ι) : R i j ^ 2 ≤ r i := by
    apply pow_le_pow_left₀ (hnn i j)
    change c⁻¹ * Z i j ≤ _
    rw [inv_mul_le_iff₀ hc']
    refine (entry_le ht hdiag ε he' he'' i j).trans_eq ?_
    unfold c
    field_simp [(sub_pos.mpr ht).ne']
    ring
  have hrow := normalized_rows hposR hnn r hr (fun _ => sq_nonneg _) hr1 htr'
  have hsum : (∑ i, ε i * (2 - ε i / (1 + s))) ≤ 147 := by
    calc
      _ = (1 + s) * ∑ i, (1 - r i) := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        unfold r
        field_simp
        ring
      _ ≤ (1 + 0.000001) * ((8 / 7) * 128.1) := by
        have hnn' := sum_nonneg (s := univ) fun i _ => sub_nonneg.mpr (hr1 i)
        exact mul_le_mul (by linarith) (hrow.trans (by gcongr)) hnn' (by norm_num)
      _ ≤ 147 := by norm_num
  refine ⟨hsum, (sum_le_sum fun i _ => ?_).trans hsum⟩
  nlinarith [mul_le_mul_of_nonneg_left (he1 i) (he i)]

end SC.Spectral
