import SphericalCodes.Spectral.Spectrum

/-! # The cubic identity and the second and fourth moments

We sum over the complete eigenvalue list. A copy of one assigned to the
bottom group contributes four to the cubic. Its multiplicity is therefore
exactly the unused part of the rank bound.
-/

noncomputable section
namespace SC.Spectral
open Matrix Finset

variable {ι : Type*} [Fintype ι]

/-- The contribution to the cubic from eigenvalues strictly below one. -/
def lowerCube (t : ℝ) : ℝ := if t < 1 then (1 + t) ^ 2 * (2 - t) else 0

/-- The contribution from the possible exceptional eigenvalue above one. -/
def upperCube (t : ℝ) : ℝ := if 1 < t then (t - 1) ^ 2 * (t + 2) else 0

theorem lowerCube_nn (t : ℝ) : 0 ≤ lowerCube t := by
  unfold lowerCube
  split
  · exact mul_nonneg (sq_nonneg _) (by linarith)
  exact le_rfl

theorem upperCube_le {t C : ℝ} (hc : 1 ≤ C) (ht : t ≤ C) :
    upperCube t ≤ (C - 1) ^ 2 * (C + 2) := by
  unfold upperCube
  split
  · gcongr
  exact mul_nonneg (sq_nonneg _) (by linarith)

private theorem cube_id (t : ℝ) :
    lowerCube t + t ^ 3 =
      3 * t - 2 + (if t < 1 then (4 : ℝ) else 0) + upperCube t := by
  rcases lt_trichotomy t 1 with h | rfl | h
  · simp only [lowerCube, upperCube, if_pos h, if_neg h.not_gt]
    ring
  · norm_num [lowerCube, upperCube]
  · simp only [lowerCube, upperCube, if_neg h.not_gt, if_pos h]
    ring

theorem sum_above_bound {e : ι → ℝ} (h : #{i | 1 < e i} ≤ 1)
    (f : ι → ℝ) {C : ℝ} (hc : 0 ≤ C) (hf : ∀ i, 1 < e i → f i ≤ C) :
    (∑ i, if 1 < e i then f i else 0) ≤ C := by
  rw [← sum_filter]
  refine (sum_le_card_nsmul _ _ C fun i hi => hf i (mem_filter.mp hi).2).trans ?_
  rw [nsmul_eq_mul]
  have h' : (#{i | 1 < e i} : ℝ) ≤ 1 := by exact_mod_cast h
  simpa using mul_le_mul_of_nonneg_right h' hc

variable [DecidableEq ι] {G Q : Matrix ι ι ℝ} {s : ℝ} {d k : ℕ}

theorem trace_shift (hdiag : ∀ i, G i i = 1) (hs' : s < 1) : trace (shift s G) = 0 :=
  sum_eq_zero fun i _ => shift_diag hs' hdiag i

theorem pow_entry_nn (h : ∀ i j, 0 ≤ Q i j) (m : ℕ) (i j : ι) :
    0 ≤ (Q ^ m) i j := by
  induction m generalizing i j with
  | zero =>
    rw [pow_zero, one_apply]
    split <;> norm_num
  | succ m ih =>
    rw [pow_succ, mul_apply]
    exact sum_nonneg fun l _ => mul_nonneg (ih i l) (h l j)

theorem trace_pow_nn (h : ∀ i j, 0 ≤ Q i j) (m : ℕ) : 0 ≤ (Q ^ m).trace :=
  sum_nonneg fun i _ => pow_entry_nn h m i i

theorem cube_identity (hQ : Q.IsHermitian) (hz : Q.trace = 0)
    (hn : Fintype.card ι = 2 * d + k) :
    (∑ i, lowerCube (hQ.eigenvalues i)) + (Q ^ 3).trace + 2 * k +
      4 * ((d : ℝ) - #{i | hQ.eigenvalues i < 1}) = ∑ i, upperCube (hQ.eigenvalues i) := by
  have h := congrArg (fun f : ι → ℝ => ∑ i, f i)
    (funext fun i => cube_id (hQ.eigenvalues i))
  simp only [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, ← sum_filter,
    sum_const, nsmul_eq_mul, card_univ, ← trace_eig hQ, hz] at h
  rw [trace_pow hQ]
  have hnr : (Fintype.card ι : ℝ) = 2 * d + k := by exact_mod_cast hn
  linarith only [h, hnr]

theorem cube_le (hQ : Q.IsHermitian) (hz : Q.trace = 0)
    (hn : Fintype.card ι = 2 * d + k) (hd : #{i | hQ.eigenvalues i < 1} ≤ d)
    (h1 : #{i | 1 < hQ.eigenvalues i} ≤ 1) {C : ℝ} (hc : 1 ≤ C)
    (hb : ∀ i, hQ.eigenvalues i ≤ C) :
    (∑ i, lowerCube (hQ.eigenvalues i)) + (Q ^ 3).trace + 2 * k ≤ (C - 1)^2 * (C + 2) := by
  have ha : (∑ i, upperCube (hQ.eigenvalues i)) ≤ (C - 1)^2 * (C + 2) := by
    exact sum_above_bound h1 _ (mul_nonneg (sq_nonneg _) (by linarith)) fun i hi =>
      by simpa only [upperCube, if_pos hi] using upperCube_le hc (hb i)
  have hd' : (#{i | hQ.eigenvalues i < 1} : ℝ) ≤ d := by exact_mod_cast hd
  linarith only [cube_identity hQ hz hn, ha, hd']

theorem cube_top (hQ : Q.IsHermitian) (hz : Q.trace = 0)
    (hn : Fintype.card ι = 2 * d + k) (hd : #{i | hQ.eigenvalues i < 1} ≤ d)
    (h1 : #{i | 1 < hQ.eigenvalues i} ≤ 1) (hk : 0 < k) (hnn : ∀ i j, 0 ≤ Q i j) :
    ∃ j, 1 < hQ.eigenvalues j ∧ (∀ i, i ≠ j → hQ.eigenvalues i ≤ 1) ∧
      2 * (k : ℝ) ≤ (hQ.eigenvalues j - 1)^2 * (hQ.eigenvalues j + 2) := by
  have ha (C : ℝ) (hc : 1 ≤ C) (hb : ∀ i, hQ.eigenvalues i ≤ C) :
      2 * (k : ℝ) ≤ (C - 1)^2 * (C + 2) := by
    linarith only [cube_le hQ hz hn hd h1 hc hb, trace_pow_nn hnn 3,
      sum_nonneg (s := univ) (fun i _ => lowerCube_nn (hQ.eigenvalues i))]
  have hex : ∃ i, 1 < hQ.eigenvalues i := by
    by_contra! h
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    linarith [ha 1 le_rfl h]
  obtain ⟨j,hj⟩ := hex
  have hrest (i : ι) (hi : i ≠ j) : hQ.eigenvalues i ≤ 1 := by
    by_contra! he
    exact hi (card_le_one.mp h1 i (by simp [he]) j (by simp [hj]))
  refine ⟨j, hj, hrest, ha _ hj.le fun i => ?_⟩
  by_cases hi : i = j
  · subst i
    exact le_rfl
  exact (hrest i hi).trans hj.le

theorem shift_cube (hs : 0 < s) (hs' : s < 1) (hpos : G.PosSemidef)
    (hdiag : ∀ i, G i i = 1) (hceil : ∀ i j, i ≠ j → G i j ≤ s)
    (hrank : G.rank ≤ d) (hn : Fintype.card ι = 2*d+k) :
    (∑ i, lowerCube ((shift_h s G hpos).eigenvalues i)) + 2 * k ≤
      (1 + Fintype.card ι * (s / (1 - s))) ^ 3 := by
  let C : ℝ := 1 + Fintype.card ι * (s / (1 - s))
  have hc : 1 ≤ C := le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) (div_pos hs (sub_pos.mpr hs')).le)
  have ha := cube_le (shift_h s G hpos) (trace_shift hdiag hs') hn
    ((shift_num_below hs hs' hpos).trans hrank) (shift_num_above hs' hpos) hc
    (fun i => (abs_le.mp (shift_abs_bound hs hs' hpos hdiag hceil i)).2)
  change _ ≤ C ^ 3
  linarith only [ha, hc, trace_pow_nn (shift_nonneg hs' hdiag hceil) 3]

/-- The second moment keeps the contribution of the top eigenvalue. -/
theorem second_moment (hQ : Q.IsHermitian) (hz : Q.trace = 0)
    (hn : Fintype.card ι = 2 * d + k) (hd : #{i | hQ.eigenvalues i < 1} ≤ d)
    (j : ι) (ht : 1 ≤ hQ.eigenvalues j) :
    (Fintype.card ι : ℝ) + 2 * k + (1 + hQ.eigenvalues j)^2 - 4 ≤ (Q * Q).trace := by
  let e := hQ.eigenvalues
  have hf (i : ι) :
      3 - 2 * e i - (if e i < 1 then (4 : ℝ) else 0) +
        (if j = i then (1 + e j)^2 - 4 else 0) ≤ e i ^ 2 := by
    by_cases hij : j = i
    · subst i
      rw [if_neg (not_lt.mpr ht), if_pos rfl]
      linarith
    rw [if_neg hij]
    split <;> nlinarith [sq_nonneg (1 + e i)]
  have hsum := sum_le_sum (s := univ) fun i _ => hf i
  rw [sum_add_distrib, sum_ite_eq, if_pos (mem_univ j)] at hsum
  simp only [sum_sub_distrib, ← Finset.mul_sum, ← sum_filter, sum_const, card_univ,
    nsmul_eq_mul] at hsum
  have hnr : (Fintype.card ι : ℝ) = 2 * d + k := by exact_mod_cast hn
  have hd' : (#{i | e i < 1} : ℝ) ≤ d := by exact_mod_cast hd
  have hz' : ∑ i, e i = 0 := (trace_eig hQ).symm.trans hz
  rw [trace_sq hQ]
  change _ + (1 + e j)^2 - 4 ≤ ∑ i, e i ^ 2
  linarith only [hsum, hnr, hd', hz']

theorem lower_fourth {t C : ℝ} (ht : |t| ≤ C) (h : t ≤ 1) :
    (t ^ 2 - 1) ^ 2 ≤ (1 + C) * lowerCube t := by
  rcases h.eq_or_lt with rfl | h
  · norm_num [lowerCube]
  rw [lowerCube, if_pos h]
  have ha : (1 - t) ^ 2 ≤ (1 + C) * (2 - t) := by
    have hn := (abs_le.mp ht).1
    nlinarith only [mul_nonneg (show 0 ≤ C + t by linarith) (show 0 ≤ 2 - t by linarith),
      show 0 ≤ 1 - t by linarith]
  nlinarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg (1 + t))]

theorem fourth_moment (hQ : Q.IsHermitian) (h1 : #{i | 1 < hQ.eigenvalues i} ≤ 1)
    {C : ℝ} (hc : 1 ≤ C) (hb : ∀ i, |hQ.eigenvalues i| ≤ C) :
    frobSq (Q * Q - 1) ≤ (C ^ 2 - 1) ^ 2 +
      (1 + C) * ∑ i, lowerCube (hQ.eigenvalues i) := by
  let e := hQ.eigenvalues
  have hi (i : ι) : (e i ^ 2 - 1) ^ 2 ≤
      (if 1 < e i then (e i ^ 2 - 1) ^ 2 else 0) + (1 + C) * lowerCube (e i) := by
    split
    · exact le_add_of_nonneg_right (mul_nonneg (by linarith) (lowerCube_nn _))
    · rw [zero_add]
      exact lower_fourth (hb i) (by order)
  have ha := sum_above_bound h1 (fun i => (e i ^ 2 - 1) ^ 2) (sq_nonneg (C ^ 2 - 1))
    (fun i h => by
      change 1 < e i at h
      have hb' : e i ≤ C := (abs_le.mp (hb i)).2
      gcongr
      nlinarith)
  rw [frobSq_sq_sub_one hQ]
  refine (sum_le_sum (s := univ) fun i _ => hi i).trans ?_
  rw [sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add_left ha _

end SC.Spectral
