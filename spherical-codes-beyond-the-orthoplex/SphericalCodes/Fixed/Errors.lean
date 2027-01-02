import SphericalCodes.Fixed.Defect

/-!
# Error bounds for near equality

The bounds depend just on the excess parameter h and the cost c. They
vanish as c decreases to √h. Writing them explicitly keeps the proof
independent of subsequences or a limit space for the tables.
-/

noncomputable section
open scoped RealInnerProductSpace Classical
open Finset
namespace SC.Fixed.Table

namespace Error

variable (h : ℕ) (c : ℝ)

def M := (2*c)^2
def total := 2 * h * (c - Real.sqrt h)
def mix := Real.sqrt (4*c * total h c)
def support := Real.sqrt (2*c * (2 * (M c ^ 2 + h)) * total h c)
def length := Real.sqrt (2*c * total h c) +
  Real.sqrt h * (c - Real.sqrt h) + Real.sqrt h * Real.sqrt (c * (2*(c - Real.sqrt h)))
def square := 2 * M c ^ 2 * length h c + 4 * M c * (1+2*c) * support h c
def cov := square h c + 2 * M c ^ 2 * length h c
def replace := 2 * M c * (2*c) * (M c + Real.sqrt h) * mix h c
def transfer := M c ^ 2 * Real.sqrt (cov h c)
def boundB := (square h c + 2 * Real.sqrt h * (replace h c + transfer h c)) /
  (2 * h * (Real.sqrt h - 1))
def gap := ((h+1 : ℕ) : ℝ) - c * Real.sqrt (h+1 : ℕ)
def boundK := boundB h c / (gap h c)^2
def final := (M c ^ 2 + 2*M c + h) *
  ((support h c + (M c ^ 2 + h) * Real.sqrt (boundK h c)) / c + 2*length h c)

lemma gap_pos : 0 < gap h (Real.sqrt h) := by
  unfold gap
  have h₁ := Real.sqrt_lt_sqrt (Nat.cast_nonneg h)
    (show (h:ℝ) < ((h+1:ℕ) : ℝ) by simp)
  have h₂ := mul_lt_mul_of_pos_right h₁
    (by positivity : 0 < Real.sqrt (h+1 : ℕ))
  rw [← sq, Real.sq_sqrt (Nat.cast_nonneg _)] at h₂
  exact sub_pos.mpr h₂

lemma factor {h : ℕ} (hh : 2 ≤ h) : 0 < 2 * (h:ℝ) * (Real.sqrt h - 1) := by
  have ht : (1:ℝ) < h := by exact_mod_cast (by omega : 1 < h)
  have hg : 1 < Real.sqrt h := by simpa using Real.sqrt_lt_sqrt zero_le_one ht
  exact mul_pos (by positivity) (sub_pos.mpr hg)

lemma final_zero : final h (Real.sqrt h) = 0 := by
  simp [final,length,support,boundK,boundB,square,replace,transfer,cov,mix,total]

lemma continuous {h : ℕ} (hh : 2 ≤ h) : ContinuousAt (final h) (Real.sqrt h) := by
  have hp : 0 < Real.sqrt h := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < h))
  have hg := gap_pos h
  have hf := factor hh
  unfold final boundK boundB transfer cov square replace support length mix total M gap
  unfold gap at hg
  fun_prop (disch := positivity)

end Error

namespace Frame

variable {h : ℕ} {c : ℝ} {T : Table h c} (F : T.Frame h)
open Error

def Null : Prop := ∀ a, T.vec T.W (F.z a) = 0

lemma null_trace (hf : F.Null) :
    T.E2 (fun i j => T.D i j * F.P i j) = h := by
  unfold Null at hf
  simp [F.trace_D, hf]

lemma total_bound (hf : F.Null) (hc : 0 ≤ c) : T.E2 F.q ≤ total h c := by
  have hu : T.E2 T.H ≤ c := by
    rw [T.mean_H]
    exact (sub_le_self _ T.mean_K).trans (T.le_const₂ hc fun _ _ => le_rfl)
  rw [F.q_mean,F.null_trace hf,total]
  linarith [F.H_sq_le,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg h)]

lemma mean_bounds (hf : F.Null) (hh : 0 < h) (hc : 0 ≤ c) :
    2 * Real.sqrt h - c ≤ T.E2 T.H ∧ T.E2 T.K ≤ 2 * (c - Real.sqrt h) := by
  have hp : 0 < (h:ℝ) := by exact_mod_cast hh
  have hq := T.nonneg₂ F.q_nonneg
  rw [F.q_mean,F.null_trace hf] at hq
  have hl : 2 * Real.sqrt h - c ≤ T.E2 T.H := by
    apply le_of_mul_le_mul_left _ hp
    linarith [F.H_sq_le]
  refine ⟨hl,?_⟩
  rw [T.mean_H] at hl
  linarith [T.le_const₂ (f := fun _ _ => c) hc fun _ _ => le_rfl]

lemma l_eq (hf : F.Null) (i : T.I) :
    F.l i = T.E (fun j => T.D i j * F.P i j) := by
  have hz (a : Fin h) :
      T.E (fun j => T.D i j * F.z a j) = F.z a i := by
    have ht := T.left_inner_vec (T.W i) T.W (F.z a)
    rw [hf a, inner_zero_right] at ht
    simp only [D,sub_mul,T.sub,T.delta_row,← ht,sub_zero]
  simp only [P,mul_sum,T.E_sum,mul_left_comm (T.D i _),T.scale,hz]
  rfl

lemma l_le (hf : F.Null) (_hc : 0 ≤ c) (i : T.I) : F.l i ≤ M c := by
  have ht := T.cauchy (T.D i) (F.P i)
  rw [← F.l_eq hf i,F.row_sq] at ht
  have hu : T.E (fun j => T.D i j ^ 2) ≤ M c := by
    refine T.le_const (sq_nonneg _) fun j => ?_
    exact sq_le_sq.mpr (((T.D_le i j).trans (T.H_upper i j)).trans (le_abs_self _))
  rcases (F.l_nonneg i).eq_or_lt with he|hp
  · rw [← he]; exact sq_nonneg _
  apply le_of_mul_le_mul_right _ hp
  rw [← sq]
  exact ht.trans (mul_le_mul_of_nonneg_right hu hp.le)

lemma P_abs (hf : F.Null) (hc : 0 ≤ c) (i j : T.I) : |F.P i j| ≤ M c := by
  have h : F.P i j ^ 2 ≤ F.l i * F.l j := by
    simp only [l,P,← sq]
    exact sum_mul_sq_le_sq_mul_sq univ (fun a => F.z a i) (fun a => F.z a j)
  refine le_of_sq_le_sq ?_ (sq_nonneg _)
  rw [sq_abs, sq (M c)]
  exact h.trans (mul_le_mul (F.l_le hf hc i) (F.l_le hf hc j)
    (F.l_nonneg _) (sq_nonneg _))

lemma mixed_bound (hf : F.Null) (hc : 0 ≤ c) :
    T.E2 (fun i j => |F.P i j * T.A i j - Real.sqrt h * T.A j i|) ≤ mix h c := by
  apply Real.le_sqrt_of_sq_le
  refine (T.sq_E2 _).trans ?_
  simp only [sq_abs]
  refine (T.mono₂ (g := fun i j => 4*c * F.q i j) (fun i j =>
    (F.mixed i j).trans (mul_le_mul_of_nonneg_right
      (by linarith [T.H_upper i j]) (F.q_nonneg i j)))).trans ?_
  rw [T.scale₂]
  exact mul_le_mul_of_nonneg_left (F.total_bound hf hc) (by positivity)

lemma support_bound (hf : F.Null) (hc : 0 ≤ c) :
    T.E2 (fun i j => T.H i j * |F.P i j ^ 2 - h|) ≤ support h c := by
  apply Real.le_sqrt_of_sq_le
  refine (T.sq_E2 _).trans ?_
  let b := 2 * (M c^2 + h)
  have hp (i j : T.I) : (T.H i j * |F.P i j ^ 2 - h|)^2 ≤ 2*c * b * F.q i j := by
    rw [mul_pow, sq_abs, sq (T.H i j), mul_assoc, mul_assoc]
    have hu : F.P i j ^ 2 ≤ M c ^ 2 := sq_le_sq.mpr ((F.P_abs hf hc i j).trans (le_abs_self _))
    refine mul_le_mul (T.H_upper i j) ?_
      (mul_nonneg (T.H_nonneg _ _) (sq_nonneg _)) (by positivity)
    exact (F.support_defect _ _).trans
      (mul_le_mul_of_nonneg_right (by unfold b; linarith) (F.q_nonneg i j))
  refine (T.mono₂ hp).trans ?_
  rw [T.scale₂]
  exact mul_le_mul_of_nonneg_left (F.total_bound hf hc) (by unfold b; positivity)

end Frame
end SC.Fixed.Table
