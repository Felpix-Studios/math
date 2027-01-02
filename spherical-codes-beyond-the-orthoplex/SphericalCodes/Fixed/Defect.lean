import SphericalCodes.Fixed.Frame

/-!
# Projection inequality and its defect

The nonnegative expression q records equality in both inequalities
of the projection test. Its sum also controls the mixed center terms
and the departure from constant projection length.
-/

noncomputable section
open scoped RealInnerProductSpace Classical
open Finset Module
namespace SC.Fixed.Table

variable {h n : ℕ} {c : ℝ} {T : Table h c}

namespace Frame
variable (F : T.Frame n)

def q (i j : T.I) :=
  T.H i j * (F.P i j ^ 2 + n) - 2 * Real.sqrt n * (T.D i j * F.P i j)

lemma q_split (i j : T.I) : 2 * F.q i j =
    (T.H i j + T.D i j) * (F.P i j - Real.sqrt n)^2 +
    (T.H i j - T.D i j) * (F.P i j + Real.sqrt n)^2 := by
  unfold q
  linear_combination -2 * T.H i j * Real.sq_sqrt (Nat.cast_nonneg n)

lemma q_nonneg (i j : T.I) : 0 ≤ F.q i j := by
  have hp := (abs_nonneg _).trans (T.plus i j)
  have hm := (abs_nonneg _).trans (T.minus i j)
  linarith [F.q_split i j, mul_nonneg hp (sq_nonneg (F.P i j - Real.sqrt n)),
    mul_nonneg hm (sq_nonneg (F.P i j + Real.sqrt n))]

lemma mixed (i j : T.I) :
    (F.P i j * T.A i j - Real.sqrt n * T.A j i)^2 ≤ 2 * T.H i j * F.q i j := by
  let p := F.P i j
  let r := Real.sqrt n
  have hs {x y : ℝ} (h : |x| ≤ y) (hy : y ≤ 2*T.H i j) : x^2 ≤ 2*T.H i j * y := by
    have hn := (abs_nonneg _).trans h
    exact (sq_le_sq.mpr (h.trans (le_abs_self _))).trans
      (by rw [sq]; exact mul_le_mul_of_nonneg_right hy hn)
  have hp := hs (T.plus i j) (by linarith [abs_le.mp (T.D_le i j)])
  have hm := hs (T.minus i j) (by linarith [abs_le.mp (T.D_le i j)])
  have h₁ := mul_le_mul_of_nonneg_right hp (sq_nonneg (p-r))
  have h₂ := mul_le_mul_of_nonneg_right hm (sq_nonneg (p+r))
  change (p * _ - r * _)^2 ≤ _
  rw [mul_comm 2, mul_assoc, F.q_split]
  change _ ≤ _ * ((_ + _) * (p-r)^2 + (_ - _) * (p+r)^2)
  linarith [sq_nonneg (p * T.A j i - r * T.A i j)]

lemma row_defect (i j : T.I) :
    (T.D i j * F.P i j - Real.sqrt n * T.H i j)^2 ≤ T.H i j * F.q i j := by
  have hs := sq_le_sq.mpr ((T.D_le i j).trans (le_abs_self _))
  have hw := mul_le_mul_of_nonneg_right hs (sq_nonneg (F.P i j))
  unfold q
  linarith [congrArg (fun x : ℝ => x * T.H i j ^ 2) (Real.sq_sqrt (Nat.cast_nonneg n))]

lemma support_defect (i j : T.I) :
    T.H i j * (F.P i j ^ 2 - n)^2 ≤
      2 * (F.P i j ^ 2 + n) * F.q i j := by
  have hp := (abs_nonneg _).trans (T.plus i j)
  have hm := (abs_nonneg _).trans (T.minus i j)
  have h₁ := mul_nonneg hp (sq_nonneg ((F.P i j - Real.sqrt n)^2))
  have h₂ := mul_nonneg hm (sq_nonneg ((F.P i j + Real.sqrt n)^2))
  set d := F.P i j
  set r := Real.sqrt n
  have hr : r^2 = (n:ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  rw [← hr, mul_comm 2, mul_assoc, F.q_split]
  change _ ≤ _ * ((_ + _) * (d-r)^2 + (_ - _) * (d+r)^2)
  linarith

lemma q_mean : T.E2 F.q = T.E2 (fun i j => T.H i j * F.P i j^2) +
    (n : ℝ) * T.E2 T.H - 2 * Real.sqrt n * T.E2 (fun i j => T.D i j * F.P i j) := by
  unfold q
  simp only [mul_add, T.sub₂, T.add₂, T.scale₂, mul_comm (T.H _ _) (n:ℝ)]

lemma projection (hc : 0 ≤ c) :
    (n : ℝ) - ∑ a, ‖T.vec T.W (F.z a)‖^2 ≤ c * Real.sqrt n := by
  have hu : T.E2 T.H ≤ c := by
    rw [T.mean_H]
    exact (sub_le_self _ T.mean_K).trans (T.le_const₂ hc (fun _ _ => le_rfl))
  have hq := T.nonneg₂ F.q_nonneg
  rw [F.q_mean,F.trace_D] at hq
  rcases eq_or_ne n 0 with e|e
  · subst n; simp
  have hpos : 0 < Real.sqrt n := by positivity
  apply le_of_mul_le_mul_left _ hpos
  linarith [F.H_sq_le, mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n),
    congrArg (fun x : ℝ => x * c) (Real.sq_sqrt (Nat.cast_nonneg n))]

end Frame

variable (T)

include T in
theorem lower (hc : 0 ≤ c) : Real.sqrt h ≤ c := by
  obtain ⟨F,hF⟩ := T.frame_exists
  have hl := F.projection hc
  simp only [hF, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sum_const_zero,sub_zero] at hl
  rcases eq_or_ne h 0 with e|e
  · simpa [e]
  exact le_of_mul_le_mul_right (by rw [← sq, Real.sq_sqrt (Nat.cast_nonneg h)]; exact hl)
    (by positivity : 0 < Real.sqrt h)

private lemma W_lower_unit (hc : 0 ≤ c) (v : T.V) (hv : ‖v‖ = 1) :
    ((h+1:ℕ) : ℝ) - c * Real.sqrt (h+1 : ℕ) ≤ T.E (fun i => ⟪v,T.W i⟫^2) := by
  let f i := ⟪v,T.W i⟫
  let X i := T.W i - f i • v
  have hdim : finrank ℝ (T.weighted X).range + (h+1) ≤ Fintype.card T.I := by
    have hl : (T.weighted X).range ≤ (ℝ ∙ v)ᗮ := by
      rintro _ ⟨y,rfl⟩
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      change ⟪v, ∑ i, (Real.sqrt (T.p i) * y i) • X i⟫ = 0
      simp [inner_sum,real_inner_smul_right,X,inner_sub_right,f,
        hv]
    have hd := (ℝ ∙ v).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (show v ≠ 0 by intro e; simp [e] at hv)] at hd
    have := Submodule.finrank_mono hl
    have := T.dim
    omega
  obtain ⟨F,hF⟩ := T.frame_kernel X hdim
  have hz (a : Fin (h+1)) :
      ‖T.vec T.W (F.z a)‖^2 = T.E (fun i => f i * F.z a i)^2 := by
    have hy : T.vec T.W (F.z a) = T.E (fun i => f i * F.z a i) • v := by
      have hx := hF a
      simp only [vec, X, smul_sub, sum_sub_distrib, sub_eq_zero] at hx
      rw [vec, hx, E, sum_smul]
      refine sum_congr rfl fun i _ => ?_
      rw [smul_smul, mul_assoc, mul_comm (F.z a i)]
    rw [hy,norm_smul,hv,mul_one,Real.norm_eq_abs,sq_abs]
  have hl := F.projection hc
  simp_rw [hz] at hl
  change _ ≤ T.E (fun i => f i ^ 2)
  linarith [F.bessel f]

/-- Removing one direction costs a full extra null coordinate. -/
lemma W_lower (hc : 0 ≤ c) (v : T.V) :
    (((h+1:ℕ) : ℝ) - c * Real.sqrt (h+1 : ℕ)) * ‖v‖^2 ≤
      T.E (fun i => ⟪v,T.W i⟫^2) := by
  by_cases he : v = 0
  · subst v
    simp [E]
  have hp := norm_pos_iff.mpr he
  have hl := T.W_lower_unit hc (‖v‖⁻¹ • v) (by simp [norm_smul, hp.ne'])
  simp only [real_inner_smul_left, mul_pow, T.scale, inv_pow] at hl
  rw [mul_comm]
  exact (le_inv_mul_iff₀ (by positivity : 0 < ‖v‖^2)).mp hl

end SC.Fixed.Table
