import SphericalCodes.Spectral.Polynomial
import SphericalCodes.Spectral.Tail

/-! # Entrywise fourth powers on the unpaired block

Instead of removing bad rows, divide the error charged to each row by that
row's squared mass. The polynomial bound then controls all rows at once.
-/

noncomputable section
namespace SC.Spectral
open Matrix Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] {Z : Matrix ι ι ℝ}

theorem walk_lower (hz : Z.IsHermitian) (h : ∀ i j, 0 ≤ Z i j) {i j : ι} (hij : i ≠ j) :
    Z i j * ((Z * Z) i i + (Z * Z) j j - Z i j ^ 2 - 1) ≤ polyMat Z i j := by
  have hrow (l : ι) : Z i l ^ 2 * Z i j +
      (if j = l then Z i j * (Z * Z) j j - Z i j ^ 3 else 0) ≤ Z i l * (Z * Z) l j := by
    split
    next e => subst l; exact le_of_eq (by ring)
    next =>
      have h2 : Z l i * Z i j ≤ (Z * Z) l j := by
        rw [mul_apply]
        exact single_le_sum (f := fun k => Z l k * Z k j)
          (fun k _ => mul_nonneg (h l k) (h k j)) (mem_univ i)
      rw [symm_apply hz i l] at h2
      linarith only [mul_le_mul_of_nonneg_left h2 (h i l)]
  have h3 := sum_le_sum (s := univ) fun l _ => hrow l
  rw [sum_add_distrib, sum_ite_eq, if_pos (mem_univ j), ← sum_mul, ← sq_diag hz,
    ← mul_apply, ← sq, ← pow_succ'] at h3
  rw [polyMat, Matrix.sub_apply, Matrix.sub_apply, Matrix.add_apply, one_apply, if_neg hij]
  rw [← sq]
  norm_num at h3
  linarith only [h3, pow_entry_nn h 2 i j]

private theorem scalar {x u v a b δ : ℝ} (hd : 0 < δ) (_hd' : δ ≤ 1)
    (hx : 0 < x) (hx' : x ≤ 1 - δ / 2) (hu : 0 < u) (hv : 0 < v)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : x * (u + v - x ^ 2 - 1) ≤ (a + b) / 2) :
    δ / 2 * x ^ 4 ≤
      ((a + 2 * |u - 1|) / u + (b + 2 * |v - 1|) / v) * x ^ 2 := by
  have hu' : 1 - δ/4 ≤ (1 - δ/4) * u + |u - 1| := by
    nlinarith [le_abs_self (u - 1), neg_le_abs (u - 1),
      mul_nonneg hd.le (sub_nonneg.mpr (le_abs_self (u - 1))),
      mul_nonneg (show 0 ≤ 1 - δ / 4 by linarith) (sub_nonneg.mpr (neg_le_abs (u - 1)))]
  have hv' : 1 - δ/4 ≤ (1 - δ/4) * v + |v - 1| := by
    nlinarith [le_abs_self (v - 1), neg_le_abs (v - 1),
      mul_nonneg hd.le (sub_nonneg.mpr (le_abs_self (v - 1))),
      mul_nonneg (show 0 ≤ 1 - δ / 4 by linarith) (sub_nonneg.mpr (neg_le_abs (v - 1)))]
  have hxx : x ^ 2 ≤ 1 - δ / 2 := by nlinarith
  have he : δ/4 * (u + v) ≤ (u + v - x ^ 2 - 1) + |u - 1| + |v - 1| := by
    linarith only [hu', hv', hxx]
  have h1 : δ/2 * x ^ 2 * (u+v) ≤ a + 2 * |u - 1| + (b + 2 * |v - 1|) := by
    have hx1 : x ≤ 1 := by linarith
    linarith only [hp, mul_le_mul_of_nonneg_left he hx.le,
      mul_le_mul_of_nonneg_left (show x ^ 2 ≤ x by nlinarith) (show 0 ≤ δ * (u+v) by positivity),
      mul_le_mul_of_nonneg_right hx1 (abs_nonneg (u - 1)),
      mul_le_mul_of_nonneg_right hx1 (abs_nonneg (v - 1))]
  have h2 : δ/2 * x ^ 2 ≤ (a + 2 * |u - 1|)/u + (b + 2 * |v - 1|)/v := by
    apply le_of_mul_le_mul_right _ (show 0 < u + v by positivity)
    refine h1.trans ?_
    rw [add_mul, mul_add, mul_add, div_mul_cancel₀ _ hu.ne', div_mul_cancel₀ _ hv.ne']
    exact add_le_add (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
  linarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg x)]

theorem entry_fourth (G : Matrix ι ι ℝ) (s : ℝ) (d k : ℕ) (hs : 0 < s) (hs' : s < 1)
    (hpos : G.PosSemidef) (hdiag : ∀ i, G i i = 1)
    (hceil : ∀ i j, i ≠ j → G i j ≤ s) (hrank : G.rank ≤ d) (hn : Fintype.card ι = 2*d+k)
    (f : κ → ι) (hf : Function.Injective f) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hsmall : ∀ i j, shift s G (f i) (f j) ≤ 1 - δ/2) :
    (∑ i, ∑ j, shift s G (f i) (f j) ^ 4) ≤
      (60 / δ) * (1 + Fintype.card ι * (s/(1-s)))^3 := by
  let Z := shift s G
  have hz : Z.IsHermitian := shift_h s G hpos
  have h := shift_nonneg hs' hdiag hceil
  obtain ⟨c,hc,hc',he⟩ := poly_weights hz
  let q (i : ι) := (Z * Z) i i
  let a (i : ι) := (c i + 2 * |q i - 1|) / q i
  have ha (i : ι) : 0 ≤ a i :=
    div_nonneg (add_nonneg (hc _) (mul_nonneg (by norm_num) (abs_nonneg _))) (sq_diag_nn hz i)
  have he' (i j : κ) : δ / 2 * Z (f i) (f j) ^ 4 ≤
      (a (f i) + a (f j)) * Z (f i) (f j) ^ 2 := by
    rcases (h (f i) (f j)).eq_or_lt with h0 | hx
    · simp [Z, ← h0]
    have hq (l m : ι) (hx : 0 < Z l m) : 0 < q l := by
      unfold q
      rw [sq_diag hz]
      exact (sq_pos_of_pos hx).trans_le
        (single_le_sum (f := fun m => Z l m ^ 2) (fun _ _ => sq_nonneg _) (mem_univ m))
    have hij : f i ≠ f j := by
      intro e
      rw [e, shift_diag hs' hdiag] at hx
      exact lt_irrefl _ hx
    have hy : 0 < Z (f j) (f i) := by rw [symm_apply hz (f i) (f j)]; exact hx
    exact scalar hδ hδ' hx (hsmall i j) (hq _ _ hx) (hq _ _ hy) (hc _) (hc _)
      ((walk_lower hz h hij).trans ((le_abs_self _).trans (he _ _)))
  have hsum := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => he' i j
  simp only [← Finset.mul_sum, add_mul, sum_add_distrib] at hsum
  have heq : (∑ i, ∑ j, a (f j) * Z (f i) (f j) ^ 2) =
      ∑ i, a (f i) * ∑ j, Z (f i) (f j) ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [symm_apply hz (f i) (f j)]
  rw [heq] at hsum
  have hm (i : κ) : a (f i) * (∑ j, Z (f i) (f j) ^ 2) ≤ c (f i) + 2 * |q (f i) - 1| := by
    have hq : (∑ j, Z (f i) (f j) ^ 2) ≤ q (f i) := by
      unfold q
      rw [sq_diag hz]
      exact sum_inj_le f hf (fun j => Z (f i) j ^ 2) (fun _ => sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left hq (ha _)).trans ?_
    unfold a
    by_cases h0 : q (f i) = 0
    · rw [h0, mul_zero]
      exact add_nonneg (hc _) (mul_nonneg (by norm_num) (abs_nonneg _))
    rw [div_mul_cancel₀ _ h0]
  have hr := (sum_le_sum (s := univ) fun i _ => hm i).trans
    (sum_inj_le f hf (fun i => c i + 2 * |q i - 1|) fun i =>
      add_nonneg (hc i) (mul_nonneg (by norm_num) (abs_nonneg _)))
  rw [sum_add_distrib, ← Finset.mul_sum, hc'] at hr
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  linarith only [hsum, hr, diagonal_bound G s d k hs hs' hpos hdiag hceil hrank hn,
    poly_budget G s d k hs hs' hpos hdiag hceil hrank hn, trace_pow_nn h 3]

end SC.Spectral
