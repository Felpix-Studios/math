import SphericalCodes.Fixed.Selection

/-!
# Projection tests for the selected cells

The discarded coefficients have small weighted mass. The coefficients
on the selected cells have zero cell means, so the partition estimates
control their contributions.
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators Classical
open Finset SC.Fixed.Energy
namespace SC.Fixed.Approx.Selection

variable {h : ℕ} {c C ε τ u : ℝ} {A : Approx h c C ε} (T : A.Selection τ u)

def sums : (A.J → ℝ) →ₗ[ℝ] (T.S → ℝ) where
  toFun f s := row T.L s f
  map_add' f g := by ext; simp [row, mul_add, expect_add_distrib]
  map_smul' a f := by ext; simp [row, mul_expect, mul_left_comm a]

private def keep (z : A.J → ℝ) (i : A.J) := if T.L i ∈ T.S then z i else 0
private def drop (z : A.J → ℝ) (i : A.J) := if T.L i ∈ T.S then 0 else z i

private lemma decomp (z : A.J → ℝ) : z = T.keep z + T.drop z := by
  ext i
  simp [keep, drop]
  split <;> simp

private lemma keep_zero (z : A.J → ℝ) (i : A.J) (hi : T.L i ∉ T.S) :
    T.keep z i = 0 := by simp [keep, hi]

private lemma keep_vanishes (z : A.J → ℝ) (hz : z ∈ T.sums.ker) :
    Vanishes T.L (T.keep z) := by
  apply (vanishes_iff _ _).mpr
  intro s
  by_cases h : s ∈ T.S
  · have hs : row T.L s z = 0 := congrFun (LinearMap.mem_ker.mp hz) ⟨s,h⟩
    rw [← hs]
    refine expect_congr rfl fun i _ => ?_
    by_cases hi : T.L i = s <;> simp [keep, ind, hi, h]
  · refine expect_eq_zero fun i _ => ?_
    by_cases hi : T.L i = s <;> simp [keep, ind, hi, h]

private lemma keep_norm (z : A.J → ℝ) (hz : (𝔼 i, z i ^ 2) ≤ 1) :
    (𝔼 i, T.keep z i ^ 2) ≤ 1 := by
  refine le_trans (avg_mono fun i => ?_) hz
  unfold keep
  split <;> simp [sq_nonneg]

private lemma drop_control (z : A.J → ℝ) (hz : (𝔼 i, z i ^ 2) ≤ 1)
    (hu : 0 ≤ u) (he : ε ≤ (u/2)^2) :
    A.Control (T.drop z) u := by
  refine A.control_bad hu ?_ he (fun i => T.L i ∈ T.S) T.sparse (fun i hi => by simp [drop,hi])
  refine le_trans (avg_mono fun i => ?_) hz
  unfold drop
  split <;> simp [sq_nonneg]

private lemma coef_control {s : T.P} (hs : s ∈ T.S) (ht : 0 ≤ τ) (ht' : τ ≤ 1) :
    A.Control (coeff T.L s) 2 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · simp only [abs_of_nonneg (coeff_nonneg _ _ _)]
    exact (T.weights s hs).trans (by linarith)
  · exact (T.diag s hs).trans (by nlinarith)

lemma pair_bound (s t : T.S) (a b : Bool) (hc : 0 ≤ c) (ht : 0 ≤ τ) :
    ⟪A.Y a (coeff T.L ↑s), A.Y b (coeff T.L ↑t)⟫ ≤
      c * (1+τ) * (1+τ) + τ^2 + if s = t then sign a * sign b / mass T.L ↑s else 0 := by
  have hb := (form_mono (A.B_le hc a b) (coeff_nonneg T.L ↑s) (coeff_nonneg T.L ↑t)).trans
    (A.R_bound hc (coeff_nonneg T.L ↑s) (coeff_nonneg T.L ↑t)
      (T.weights s s.property) (T.weights t t.property) ht ht
      (T.diag s s.property) (T.diag t t.property))
  rw [A.Y_inner, coeff_product T.L s t (T.pos s s.property), sq τ]
  refine add_le_add hb ?_
  by_cases h : s = t
  · subst t
    simp [div_eq_mul_inv]
  · simp [h, Subtype.coe_ne_coe.mpr h]

/-- With this choice the contribution of a discarded coefficient is
at most τ in every test. -/
structure Budget (c ε τ u : ℝ) : Prop where
  hc : 0 ≤ c
  ht : 0 ≤ τ
  ht' : τ ≤ 1/8
  hu : 0 ≤ u
  he : ε ≤ (u/2)^2
  he' : ε ≤ 1
  budget : 18 * (c+1) * u ≤ τ

lemma axis_lower (H : Budget c ε τ u) (z : A.J → ℝ) (hz : z ∈ T.sums.ker)
    (h1 : (𝔼 i, z i ^ 2) = 1) : 1/2 ≤ ⟪A.Y true z, A.Y true z⟫ := by
  have hb := T.drop_control z h1.le H.hu H.he
  have hg := T.keep_norm z h1.le
  have hk := T.lower (T.keep z) hg (T.keep_vanishes z hz) (T.keep_zero z)
  have h₁ := abs_le.mp (hb.B_form (A.control_full h1.le H.he') H.hc true true)
  have h₂ := abs_le.mp ((A.control_full hg H.he').B_form hb H.hc true true)
  have he : form (A.B true true) z z =
      form (A.B true true) (T.keep z) (T.keep z) + form (A.B true true) (T.keep z) (T.drop z) +
      form (A.B true true) (T.drop z) z := by
    rw [← form_add_right, ← T.decomp z, ← form_add_left, ← T.decomp z]
  rw [A.Y_inner, sign_sq, one_mul]
  simp_rw [← sq, h1, he]
  linarith [H.budget, H.ht']

lemma axis_upper (H : Budget c ε τ u) (z : A.J → ℝ) (hz : z ∈ T.sums.ker)
    (h1 : (𝔼 i, z i ^ 2) = 1) (s : T.S) (a : Bool) :
    ⟪A.Y a (coeff T.L ↑s), A.Y true z⟫ ≤ 2 * τ := by
  have ho : row T.L s z = 0 := congrFun (LinearMap.mem_ker.mp hz) s
  have hk := T.small s s.property a (T.keep z) (T.keep_norm z h1.le)
    (T.keep_vanishes z hz) (T.keep_zero z)
  have hb := T.drop_control z h1.le H.hu H.he
  have hc := T.coef_control s.property H.ht (by linarith [H.ht'])
  have ha := (abs_le.mp (hc.B_form hb H.hc a true)).2
  rw [A.Y_inner, coeff_row, ho, zero_div, mul_zero, add_zero, T.decomp z, form_add_right]
  linarith [H.budget]

end SC.Fixed.Approx.Selection
