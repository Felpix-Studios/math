import SphericalCodes.Spectral.Polynomial
import SphericalCodes.Spectral.Tail

/-! # Fourth moment of a principal block -/

noncomputable section
namespace SC.Spectral
open Matrix Finset

private def cost (t : ℝ) : ℝ := if 1 < t then 0 else -poly t

private theorem cost_nn (t : ℝ) : 0 ≤ cost t := by
  unfold cost
  split
  · exact le_rfl
  rw [neg_nonneg, poly]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {Q : Matrix κ κ ℝ}

private theorem cost_le (hQ : Q.IsHermitian) (h : ∀ i j, 0 ≤ Q i j) (hz : Q.trace = 0)
    (h1 : #{i | 1 < hQ.eigenvalues i} ≤ 1) (C : ℝ) (hc : 1 ≤ C)
    (hb : ∀ i, hQ.eigenvalues i ≤ C) :
    (∑ i, cost (hQ.eigenvalues i)) ≤ 4 * C ^ 3 + Fintype.card κ - trace (Q * Q) := by
  have hc' : 0 < C := by linarith
  have ha := sum_above_bound h1 (fun i => poly (hQ.eigenvalues i))
    (show 0 ≤ 4 * C ^ 3 by positivity)
    (fun i hi => (le_abs_self _).trans (poly_upper hi (hb i)))
  have he : (∑ i, cost (hQ.eigenvalues i)) =
      (∑ i, if 1 < hQ.eigenvalues i then poly (hQ.eigenvalues i) else 0) -
        ∑ i, poly (hQ.eigenvalues i) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by unfold cost; split <;> simp
  linarith only [ha, he, trace_pow_nn h 3, poly_trace hQ hz]

private theorem fourth_scalar {M T w t : ℝ} (hm : 2 < M)
    (hw : |t| ≤ w) (ht : t < -M → |t| ≤ T) :
    (t ^ 2 - 1) ^ 2 ≤
      (1 + M) * cost t + (if 1 < t then w ^ 4 else 0) +
        min w T * (if t < -M then |t| ^ 3 else 0) := by
  by_cases h : t < -M
  · rw [if_pos h, if_neg (show ¬ 1 < t by linarith), add_zero]
    refine le_add_of_nonneg_of_le (mul_nonneg (by linarith) (cost_nn t)) ?_
    have hx := mul_le_mul_of_nonneg_right (le_min hw (ht h)) (pow_nonneg (abs_nonneg t) 3)
    refine le_trans ?_ hx
    rw [← pow_succ', show (3 : ℕ) + 1 = 4 from rfl, show (4 : ℕ) = 2 * 2 from rfl,
      pow_mul, sq_abs]
    nlinarith
  rw [if_neg h, mul_zero, add_zero]
  by_cases hu : 1 < t
  · rw [if_pos hu]
    refine le_add_of_nonneg_of_le (mul_nonneg (by linarith) (cost_nn _)) ?_
    nlinarith only [pow_le_pow_left₀ (show 0 ≤ t by linarith)
      ((le_abs_self t).trans hw) 4, show 1 ≤ t ^ 2 by nlinarith]
  rw [if_neg hu, add_zero, cost, if_neg hu, poly]
  have h0 : 0 ≤ 1 - t := by linarith
  nlinarith only [mul_le_mul_of_nonneg_right (show 1 - t ≤ 1 + M by linarith)
    (mul_nonneg h0 (sq_nonneg (1+t)))]

private theorem fourth_le (hQ : Q.IsHermitian) (h : ∀ i j, 0 ≤ Q i j) (hz : Q.trace = 0)
    (h1 : #{i | 1 < hQ.eigenvalues i} ≤ 1)
    {M T w C B : ℝ} (hm : 2 < M) (ht : 0 ≤ T) (hw : 1 ≤ w) (hc : w ≤ C)
    (hb : ∀ i, |hQ.eigenvalues i| ≤ w)
    (hsum : (∑ i, if hQ.eigenvalues i < -M then |hQ.eigenvalues i| ^ 3 else 0) ≤ B)
    (hB : B ≤ T ^ 3) :
    frobSq (Q * Q - 1) ≤
      (1 + M) * (4 * C ^ 3 + Fintype.card κ - trace (Q * Q)) + 1 + w ^ 4 + min w T * B := by
  let e := hQ.eigenvalues
  have ht' (i : κ) (hi : e i < -M) : |e i| ≤ T := by
    have ha (j : κ) (_ : j ∈ univ) : 0 ≤ if e j < -M then |e j| ^ 3 else 0 := by
      split <;> positivity
    apply (pow_le_pow_iff_left₀ (abs_nonneg (e i)) ht (by decide : (3:ℕ) ≠ 0)).mp
    have hle := single_le_sum ha (mem_univ i)
    rw [if_pos hi] at hle
    exact hle.trans (hsum.trans hB)
  have hx := sum_le_sum (s := univ) fun i _ => fourth_scalar hm (hb i) (ht' i)
  simp only [sum_add_distrib, ← Finset.mul_sum] at hx
  have hs := cost_le hQ h hz h1 C (hw.trans hc) (fun i => (abs_le.mp (hb i)).2.trans hc)
  have ha := sum_above_bound h1 (fun _ => w ^ 4)
    (show 0 ≤ w ^ 4 from by positivity) (fun _ _ => le_rfl)
  rw [frobSq_sq_sub_one hQ]
  linarith only [hx, ha, mul_le_mul_of_nonneg_left hs (show 0 ≤ 1 + M by linarith),
    mul_le_mul_of_nonneg_left hsum (le_min (show 0 ≤ w by linarith) ht)]

theorem block_fourth (G : Matrix ι ι ℝ) (s : ℝ) (d k : ℕ) (hs : 0 < s) (hs' : s < 1)
    (hpos : G.PosSemidef) (hdiag : ∀ i, G i i = 1)
    (hceil : ∀ i j, i ≠ j → G i j ≤ s) (hrank : G.rank ≤ d) (hn : Fintype.card ι = 2*d+k)
    (f : κ → ι) (hf : Function.Injective f) (M T : ℝ) (hM : 2 < M) (hT : 0 ≤ T)
    (hB : ((1 + Fintype.card ι * (s/(1-s)))^3 - 2*k)/(1 - 3/M^2) ≤ T^3) :
    let Q := (shift s G).submatrix f f
    let w := 1 + Fintype.card κ * (s/(1-s))
    let C := 1 + Fintype.card ι * (s/(1-s))
    frobSq (Q * Q - 1) ≤ (1 + M) * (4 * C^3 + Fintype.card κ - trace (Q * Q)) +
      1 + w^4 + min w T * ((C^3 - 2*k)/(1 - 3/M^2)) := by
  have hp := div_pos hs (sub_pos.mpr hs')
  have hQ := (shift_h s G hpos).submatrix f
  have htail := shift_tail G s d k hs hs' hpos hdiag hceil hrank hn f hf M hM hQ
  have hd (i : κ) : G.submatrix f f i i = 1 := hdiag _
  have he (i j : κ) (hij : i ≠ j) : G.submatrix f f i j ≤ s := hceil _ _ (hf.ne hij)
  have hsub := shift_submatrix s G f hf
  let P := hpos.submatrix f
  have ha : (∑ i, if (shift_h s _ P).eigenvalues i < -M then
      |(shift_h s _ P).eigenvalues i| ^ 3 else 0) ≤
      ((1 + Fintype.card ι * (s/(1-s)))^3 - 2*k)/(1 - 3/M^2) := by
    simpa only [hsub] using htail
  dsimp only
  rw [hsub]
  refine fourth_le (shift_h s _ P) (shift_nonneg hs' hd he) (trace_shift hd hs')
    (shift_num_above hs' P) hM hT ?_ ?_ (shift_abs_bound hs hs' P hd he) ha hB
  · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hp.le)
  · gcongr
    exact Fintype.card_le_of_injective f hf

end SC.Spectral
