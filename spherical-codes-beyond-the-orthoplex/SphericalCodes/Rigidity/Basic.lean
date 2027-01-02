import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Oriented pairs

We use a single set of finite estimates for the exact bound and its stability
version. The parameter r controls the squared radius of the pair centers.
-/
noncomputable section
namespace SC.Rigidity
open scoped InnerProductSpace
open Finset

abbrev Idx (d : ℕ) := Fin (d + 1)
abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

def m (d : ℕ) : ℝ := d + 1
def s (d : ℕ) : ℝ := 1 / ((d : ℝ) + 2)
def w (d : ℕ) : ℝ := 1 - s d

variable {d : ℕ}

lemma card (d : ℕ) : (↑(Fintype.card (Idx d)) : ℝ) = m d := by simp [Idx, m]
lemma m_ge (d : ℕ) : 1 ≤ m d := by simp [m]
lemma s_pos (d : ℕ) : 0 < s d := by unfold s; positivity
lemma ms (d : ℕ) : m d * s d = w d := by
  unfold m w s
  field_simp
  ring

lemma sum_const_m (a : ℝ) : ∑ _i : Idx d, a = m d * a := by
  rw [sum_const, card_univ, nsmul_eq_mul, card]

lemma abs_sum_sq (f : Idx d → ℝ) :
    (∑ i, |f i|)^2 ≤ m d * ∑ i, (f i)^2 := by
  simpa only [card_univ, card, sq_abs] using
    (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => |f i|))

/-- Choose signs of a nonzero relation among d+1 differences. -/
theorem orient (X Y : Idx d → V d) :
    ∃ (flip : Idx d → Bool) (q : Idx d → ℝ), (∀ i, 0 ≤ q i) ∧
      (∑ i, q i) = m d ∧
      (∑ i, q i • (if flip i then Y i else X i)) =
       ∑ i, q i • (if flip i then X i else Y i) := by
  have h : ¬LinearIndependent ℝ (fun i => X i - Y i) := by
    intro hi
    have := hi.fintype_card_le_finrank
    simp [Idx, V] at this
  obtain ⟨g, hg, j, hj⟩ := Fintype.not_linearIndependent_iff.mp h
  let t := ∑ i, |g i|
  have ht : 0 < t := sum_pos' (fun _ _ => abs_nonneg _)
    ⟨j, mem_univ j, abs_pos.mpr hj⟩
  have hm : 0 < m d := lt_of_lt_of_le zero_lt_one (m_ge d)
  refine ⟨fun i => decide (g i < 0), fun i => (m d / t) * |g i|,
    fun _ => by positivity, ?_, ?_⟩
  · rw [← mul_sum]
    exact div_mul_cancel₀ _ ht.ne'
  · rw [← sub_eq_zero, ← sum_sub_distrib, ← (show (m d / t) • (∑ i, g i • (X i - Y i)) = 0 by rw [hg, smul_zero]), smul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [decide_eq_true_eq, ← smul_sub, mul_smul]
    by_cases hi : g i < 0
    · simp [hi, abs_of_neg hi, ← smul_neg]
    · simp [hi, abs_of_nonneg (le_of_not_gt hi)]

/-- An oriented matching with its normalized relation. -/
structure Pair (d : ℕ) where
  X : Idx d → V d
  Y : Idx d → V d
  q : Idx d → ℝ
  τ : ℝ
  r : ℝ
  ht : 0 ≤ τ
  hmt : m d * τ ≤ 0.001
  hsr : s d ≤ r
  hr : r ≤ 0.000001
  hX : ∀ i, ⟪X i, X i⟫_ℝ = 1
  hY : ∀ i, ⟪Y i, Y i⟫_ℝ = 1
  hXX : ∀ i j, i ≠ j → ⟪X i, X j⟫_ℝ ≤ s d + τ
  hYY : ∀ i j, i ≠ j → ⟪Y i, Y j⟫_ℝ ≤ s d + τ
  hXY : ∀ i j, i ≠ j → ⟪X i, Y j⟫_ℝ ≤ s d + τ
  he : ∀ i, (1 + ⟪X i, Y i⟫_ℝ) / 2 ≤ 256 * r
  hq : ∀ i, 0 ≤ q i
  hsum : (∑ i, q i) = m d
  hrel : (∑ i, q i • X i) = ∑ i, q i • Y i

namespace Pair
variable (p : Pair d)

def U (i : Idx d) := (1/2 : ℝ) • (p.X i + p.Y i)
def W (i : Idx d) := (1/2 : ℝ) • (p.X i - p.Y i)
def e (i : Idx d) := ⟪p.U i, p.U i⟫_ℝ
def Δ (i : Idx d) := p.e i - s d
def B := ∑ i, |p.Δ i|
def Ξ := m d * (m d - 1) * p.τ
def B₀ := p.B + p.Ξ
def σ := s d + p.τ
def v (i : Idx d) := p.q i - 1
def E : Matrix (Idx d) (Idx d) ℝ := Matrix.of fun i j =>
  ⟪p.X i, p.Y j⟫_ℝ - s d + if i = j then w d else 0

lemma r_pos : 0 < p.r := (s_pos d).trans_le p.hsr
lemma σ_pos : 0 < p.σ := add_pos_of_pos_of_nonneg (s_pos d) p.ht
include p in
lemma w_low : 0.99 ≤ w d := by unfold w; linarith [p.hsr, p.hr]
lemma mσ : m d * p.σ ≤ 1.001 := by
  unfold σ
  rw [mul_add, ms, w]
  linarith [p.hmt, s_pos d]

lemma σ_le : p.σ ≤ 1.002 * p.r := by
  have h : (m d + 1) * p.τ ≤ 0.002 := by
    nlinarith [m_ge d, p.ht, p.hmt]
  have ht : p.τ ≤ 0.002 * s d := by
    have hms : (m d + 1) * s d = 1 := by rw [add_mul, ms, w]; ring
    nlinarith only [mul_le_mul_of_nonneg_right h (s_pos d).le,
      congrArg (fun z => z * p.τ) hms]
  unfold σ
  linarith [p.hsr]

lemma B_nn : 0 ≤ p.B := sum_nonneg fun _ _ => abs_nonneg _
lemma Ξ_nn : 0 ≤ p.Ξ :=
  mul_nonneg (mul_nonneg ((zero_le_one).trans (m_ge d))
    (sub_nonneg.mpr (m_ge d))) p.ht
lemma B_le : p.B ≤ p.B₀ := le_add_of_nonneg_right p.Ξ_nn
lemma Ξ_le : p.Ξ ≤ p.B₀ := le_add_of_nonneg_left p.B_nn
lemma B₀_nn : 0 ≤ p.B₀ := p.B_nn.trans p.B_le

lemma e_eq (i : Idx d) : p.e i = (1 + ⟪p.X i, p.Y i⟫_ℝ)/2 := by
  simp only [e, U, real_inner_smul_left, real_inner_smul_right, inner_add_left,
    inner_add_right, p.hX, p.hY, real_inner_comm (p.X i) (p.Y i)]
  ring

lemma e_nn (i : Idx d) : 0 ≤ p.e i := real_inner_self_nonneg
lemma e_le (i : Idx d) : p.e i ≤ 256 * p.r := (p.e_eq i).trans_le (p.he i)
lemma abs_Δ (i : Idx d) : |p.Δ i| ≤ 256 * p.r := by
  unfold Δ
  rw [abs_le]
  constructor <;> linarith [p.e_nn i, p.e_le i, s_pos d, p.hsr]

lemma Δ_sq : ∑ i, p.Δ i ^ 2 ≤ 256 * p.r * p.B := by
  rw [B, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (p.abs_Δ i) (abs_nonneg _)

lemma E_diag (i : Idx d) : p.E i i = 2 * p.Δ i := by
  simp only [E, Matrix.of_apply, if_true, Δ, p.e_eq, w]
  ring

lemma E_off (i j : Idx d) (h : i ≠ j) : p.E i j ≤ p.τ := by
  simp only [E, Matrix.of_apply, if_neg h]
  linarith [p.hXY i j h]

lemma hYX (i j : Idx d) (h : i ≠ j) : ⟪p.Y i, p.X j⟫_ℝ ≤ p.σ :=
  (real_inner_comm _ _).trans_le (p.hXY j i h.symm)

lemma UX (i j : Idx d) (h : i ≠ j) : ⟪p.U i, p.X j⟫_ℝ ≤ p.σ := by
  rw [U, real_inner_smul_left, inner_add_left]
  linarith [p.hXX i j h, p.hYX i j h, show p.σ = s d + p.τ from rfl]

lemma UY (i j : Idx d) (h : i ≠ j) : ⟪p.U i, p.Y j⟫_ℝ ≤ p.σ := by
  rw [U, real_inner_smul_left, inner_add_left]
  unfold σ
  linarith [p.hXY i j h, p.hYY i j h]

lemma UX_self (i : Idx d) : ⟪p.U i, p.X i⟫_ℝ = p.e i := by
  rw [p.e_eq, U, real_inner_smul_left, inner_add_left, p.hX, real_inner_comm (p.X i)]
  ring
lemma UY_self (i : Idx d) : ⟪p.U i, p.Y i⟫_ℝ = p.e i := by
  rw [p.e_eq, U, real_inner_smul_left, inner_add_left, p.hY]
  ring
lemma UU (i j : Idx d) (h : i ≠ j) : ⟪p.U i, p.U j⟫_ℝ ≤ p.σ := by
  change ⟪p.U i, (1/2 : ℝ) • (p.X j + p.Y j)⟫_ℝ ≤ p.σ
  rw [real_inner_smul_right, inner_add_right]
  linarith [p.UX i j h, p.UY i j h]

lemma UU_abs (i j : Idx d) : |⟪p.U i, p.U j⟫_ℝ| ≤ 256 * p.r := by
  have h := real_inner_mul_inner_self_le (p.U i) (p.U j)
  have h' := mul_le_mul (p.e_le i) (p.e_le j) (p.e_nn j) (by linarith [p.r_pos])
  unfold e at h'
  rw [abs_le]
  constructor <;> nlinarith [p.r_pos]

end Pair
end SC.Rigidity
