import SphericalCodes.Fixed.Errors

/-!
# The length of a projection row

The row defect bounds l minus the weighted row sum of H times √h.
The mean center controls the difference between that sum and √h.
-/

noncomputable section
open scoped RealInnerProductSpace Classical
open Finset
namespace SC.Fixed.Table.Frame

variable {h : ℕ} {c : ℝ} {T : Table h c} (F : T.Frame h)
open Error

private lemma mean_center (hf : F.Null) (hh : 0 < h) (hc : 0 ≤ c) (i : T.I) :
    |T.E (T.K i)| ≤ Real.sqrt (c * (2*(c - Real.sqrt h))) := by
  let m := T.vec T.U (fun _ => 1)
  have h₁ : ‖m‖^2 = T.E2 T.K := by
    rw [← real_inner_self_eq_norm_sq]
    simpa using! T.vec_inner T.U T.U (fun _ => 1) (fun _ => 1)
  have h₂ : ⟪T.U i,m⟫ = T.E (T.K i) := by
    simpa using! T.left_inner_vec (T.U i) T.U (fun _ => 1)
  rw [← h₂]
  refine (abs_real_inner_le_norm _ _).trans (Real.le_sqrt_of_sq_le ?_)
  rw [mul_pow]
  exact mul_le_mul (T.U_bound i) (h₁.le.trans (F.mean_bounds hf hh hc).2) (sq_nonneg _) hc

private lemma mean_constant (hf : F.Null) (hh : 0 < h) (hc : 0 ≤ c) :
    |T.E (fun _ => c) - Real.sqrt h| ≤ c - Real.sqrt h := by
  have ht := (F.mean_bounds hf hh hc).1
  rw [T.mean_H] at ht
  have ht' : T.E2 (fun _ _ => c) ≤ T.E (fun _ => c) :=
    T.const_le (T.nonneg fun _ => hc)
  rw [abs_le]
  constructor <;> linarith [T.mean_K,T.const_le hc]

private lemma row_error (hf : F.Null) (hc : 0 ≤ c) :
    T.E (fun i => |F.l i - Real.sqrt h * T.E (T.H i)|) ≤
      Real.sqrt (2*c * total h c) := by
  apply Real.le_sqrt_of_sq_le
  refine (T.sq_E _).trans ?_
  have hp (i : T.I) : |F.l i - Real.sqrt h * T.E (T.H i)|^2 ≤
      T.E (fun j => 2*c * F.q i j) := by
    rw [sq_abs,F.l_eq hf, ← T.scale, ← T.sub]
    exact (T.sq_E _).trans (T.mono fun j => (F.row_defect _ _).trans
      (mul_le_mul_of_nonneg_right (T.H_upper _ _) (F.q_nonneg _ _)))
  refine (T.mono hp).trans ?_
  simp only [T.scale]
  exact mul_le_mul_of_nonneg_left (F.total_bound hf hc) (by positivity)

lemma length_bound (hf : F.Null) (hh : 0 < h) (hc : 0 ≤ c) :
    T.E (fun i => |F.l i - h|) ≤ Error.length h c := by
  have hp (i : T.I) : |F.l i - h| ≤ |F.l i - Real.sqrt h * T.E (T.H i)| +
      Real.sqrt h * (c - Real.sqrt h) + Real.sqrt h * Real.sqrt (c * (2*(c - Real.sqrt h))) := by
    have ht : T.E (T.H i) = T.E (fun _ => c) - T.E (T.K i) := T.sub _ _
    rw [ht]
    have hu := (F.mean_constant hf hh hc)
    have hv := F.mean_center hf hh hc i
    have hw := abs_le.mp (le_refl |F.l i - Real.sqrt h * (T.E (fun _ => c) - T.E (T.K i))|)
    have hpos := Real.sqrt_nonneg (h:ℝ)
    rw [abs_le]
    obtain ⟨l,u⟩ := abs_le.mp hu
    obtain ⟨l',u'⟩ := abs_le.mp hv
    constructor <;> linarith [mul_le_mul_of_nonneg_left l hpos, mul_le_mul_of_nonneg_left u hpos,
      mul_le_mul_of_nonneg_left l' hpos, mul_le_mul_of_nonneg_left u' hpos,
      Real.sq_sqrt (Nat.cast_nonneg h)]
  refine (T.mono hp).trans ?_
  rw [T.add,T.add]
  exact add_le_add (add_le_add (F.row_error hf hc)
    (T.const_le (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr (T.lower hc)))))
    (T.const_le (by positivity))

lemma mean_square_row (hf : F.Null) (hh : 0 < h) (hc : 0 ≤ c) :
    T.E (fun i => |T.E fun j => F.P i j ^ 2 - h|) ≤ 2 * Error.length h c := by
  have h₁ := F.length_bound hf hh hc
  have h₂ := (T.abs_E _).trans h₁
  rw [T.sub, F.trace_l] at h₂
  simp only [T.sub,F.row_sq]
  have hp (i : T.I) : |F.l i - T.E (fun _ => (h:ℝ))| ≤ |F.l i - h| +
      |(h:ℝ) - T.E (fun _ => (h:ℝ))| := abs_sub_le _ _ _
  refine (T.mono hp).trans ?_
  rw [T.add, two_mul]
  exact add_le_add h₁ ((T.const_le (abs_nonneg _)).trans h₂)

end SC.Fixed.Table.Frame
