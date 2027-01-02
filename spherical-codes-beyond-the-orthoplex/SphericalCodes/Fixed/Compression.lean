import SphericalCodes.Fixed.Tests

/-!
# Finite compression preserving the excess

Project the cell averages away from all linear combinations of plus
columns with zero coefficients sums on the selected cells. The tests
show that this map on coefficients is injective, and that the removed
part of every average is short. No assertion of a spectral gap for the
original Gram is needed.
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators Classical
open Finset Module SC.Fixed.Energy
namespace SC.Fixed

namespace Approx.Selection

variable {h : ℕ} {c C ε τ u : ℝ} {A : Approx h c C ε} (T : A.Selection τ u)

private def axes := (A.Y true).domRestrict T.sums.ker

private lemma scaled (z : T.sums.ker) (h : z ≠ 0) :
    ∃ (r : ℝ) (w : A.J → ℝ), 0 < r ∧ w ∈ T.sums.ker ∧ (𝔼 i, w i^2) = 1 ∧
      T.axes z = r • A.Y true w := by
  have hz : 0 < (𝔼 i, z.val i ^ 2) := by
    refine lt_of_le_of_ne (expect_nonneg fun _ _ => sq_nonneg _) ?_
    intro he
    have hs := (Fintype.expect_eq_zero_iff_of_nonneg (f := fun i => z.val i ^ 2)
      (fun i => sq_nonneg _)).mp he.symm
    apply h
    ext i
    simpa using congrFun hs i
  let r := Real.sqrt (𝔼 i, z.val i ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr hz
  refine ⟨r, r⁻¹ • z.val, hr, T.sums.ker.smul_mem _ z.property, ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_expect, inv_pow]
    have hs : r^2 = (𝔼 i, z.val i^2) := Real.sq_sqrt hz.le
    rw [← hs, inv_mul_cancel₀ (by positivity)]
  · rw [map_smul, smul_inv_smul₀ hr.ne']
    rfl

private lemma injective (H : Budget c ε τ u) : Function.Injective T.axes := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  by_contra hne
  obtain ⟨r,w,hr,hw,h1,hy⟩ := T.scaled z hne
  have hy0 : A.Y true w = 0 := (smul_eq_zero.mp (hy.symm.trans hz)).resolve_left hr.ne'
  have hl := T.axis_lower H w hw h1
  rw [hy0, inner_zero_left] at hl
  norm_num at hl

private lemma dimension (H : Budget c ε τ u) :
    finrank ℝ T.axes.rangeᗮ + h ≤ Fintype.card T.S := by
  have hu := T.axes.range.finrank_add_finrank_orthogonal
  rw [LinearMap.finrank_range_of_inj (T.injective H), show finrank ℝ A.V = A.d from
    finrank_euclideanSpace_fin] at hu
  have hv := T.sums.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at hv
  have hw := T.sums.range.finrank_le
  rw [Module.finrank_pi] at hw
  have := A.dim
  omega

private def point (s : T.S) (a : Bool) := A.Y a (coeff T.L ↑s)

private def part (s : T.S) (a : Bool) := T.axes.range.starProjection (T.point s a)

private def remaining (s : T.S) (a : Bool) : T.axes.rangeᗮ :=
  ⟨T.point s a - T.part s a, Submodule.sub_starProjection_mem_orthogonal _⟩

private lemma part_mem (s : T.S) (a : Bool) : T.part s a ∈ T.axes.range :=
  (T.axes.range.orthogonalProjectionOnto (T.point s a)).property

private lemma part_ortho (s t : T.S) (a b : Bool) :
    ⟪T.point s a, T.part t b⟫ = ⟪T.part s a, T.part t b⟫ := by
  have ho := (T.axes.range.mem_orthogonal' _).mp (T.remaining s a).property _ (T.part_mem t b)
  exact sub_eq_zero.mp ((inner_sub_left ..).symm.trans ho)

private lemma part_norm (H : Budget c ε τ u) (s : T.S) (a : Bool) :
    ‖T.part s a‖ ≤ 4 * τ := by
  by_cases h : T.part s a = 0
  · rw [h, norm_zero]
    exact mul_nonneg (by norm_num) H.ht
  obtain ⟨z,hz⟩ := LinearMap.mem_range.mp (T.part_mem s a)
  have hn : z ≠ 0 := fun e => h (hz.symm.trans (by rw [e,map_zero]))
  obtain ⟨r,w,hr,hw,h1,hy⟩ := T.scaled z hn
  have hp := hz.symm.trans hy
  have hl := T.axis_lower H w hw h1
  have hh : (1:ℝ)/2 ≤ ‖A.Y true w‖ := by
    rw [real_inner_self_eq_norm_sq] at hl
    nlinarith [norm_nonneg (A.Y true w)]
  have hpr : r ≤ 2 * ‖T.part s a‖ := by
    rw [hp, norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith
  have hub : ‖T.part s a‖^2 ≤ r * (2 * τ) := by
    rw [← real_inner_self_eq_norm_sq, ← T.part_ortho, hp, real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (T.axis_upper H w hw h1 s a) hr.le
  have hpos := norm_pos_iff.mpr h
  nlinarith [mul_le_mul_of_nonneg_right hpr H.ht]

private lemma remaining_bound (H : Budget c ε τ u) (s t : T.S) (a b : Bool) :
    ⟪T.remaining s a, T.remaining t b⟫ ≤ c*(1+τ)*(1+τ) + 17*τ^2 +
      if s = t then sign a * sign b / mass T.L ↑s else 0 := by
  have he : ⟪T.remaining s a, T.remaining t b⟫ =
      ⟪T.point s a, T.point t b⟫ - ⟪T.part s a, T.part t b⟫ := by
    rw [Submodule.coe_inner]
    change ⟪T.point s a - T.part s a, T.point t b - T.part t b⟫ = _
    have hzero : ⟪T.part s a, T.point t b - T.part t b⟫ = 0 :=
      (T.axes.range.mem_orthogonal _).mp (T.remaining t b).property _ (T.part_mem s a)
    rw [inner_sub_left, inner_sub_right, T.part_ortho, hzero, sub_zero]
  rw [he]
  have hu := (abs_real_inner_le_norm (T.part s a) (T.part t b)).trans
    (mul_le_mul (T.part_norm H s a) (T.part_norm H t b) (norm_nonneg _)
      (mul_nonneg (by norm_num) H.ht))
  unfold point
  linarith [(abs_le.mp hu).1, T.pair_bound s t a b H.hc H.ht]

/-- A finite table with all four inequalities including the diagonal. -/
def table (H : Budget c ε τ u) {b : ℝ} (hb : c*(1+τ)*(1+τ) + 17*τ^2 ≤ b) :
    Table h b where
  I := T.S
  V := T.axes.rangeᗮ
  dim := T.dimension H
  p := fun s => mass T.L ↑s
  pos := fun s => T.pos s s.property
  mass := by
    rw [sum_coe_sort]
    exact (sum_le_univ_sum_of_nonneg (mass_nonneg _)).trans (masses T.L).le
  x := T.remaining
  bound := by
    intro s t a b
    apply (T.remaining_bound H s t a b).trans
    by_cases h : s = t <;> simp [h, hb]

end Approx.Selection

/-- If the fixed-excess arrays exist to arbitrary accuracy, the finite
table problem has the same upper bound on its infimum. -/
theorem compress {h : ℕ} {c b C : ℝ} (hc : 0 ≤ c) (hb : c < b)
    (ha : ∀ ε : ℝ, 0 < ε → Nonempty (Approx h c C ε)) : Nonempty (Table h b) := by
  let τ : ℝ := min (1/8) ((b-c)/(3*c+17))
  have ht : 0 < τ := by unfold τ; have := sub_pos.mpr hb; positivity
  have ht' : τ ≤ 1/8 := min_le_left _ _
  have hk : c*(1+τ)*(1+τ) + 17*τ^2 ≤ b := by
    have hd := (le_div_iff₀ (by positivity : 0 < 3*c+17)).mp
      (show τ ≤ (b-c)/(3*c+17) from min_le_right _ _)
    have ht2 : τ^2 ≤ τ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left ht2 hc]
  let u := τ / (18*(c+1))
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨ε, he, he', heu, hsel⟩ :=
    Approx.selection_exists h hc C ht (by linarith) hu
  obtain ⟨A⟩ := ha ε he
  obtain ⟨T⟩ := hsel A
  exact ⟨T.table ⟨hc,ht.le,ht',hu.le,heu,he',by unfold u; exact le_of_eq (by field_simp)⟩ hk⟩

end SC.Fixed
