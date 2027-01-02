import SphericalCodes.Rigidity.Mass
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Inverting the corrected cross Gram

Write M = ωI − E and solve ML = E. Summing this equation in absolute
value first along rows and then over all entries gives an estimate on
the total mass of L without an infinite series.
-/
noncomputable section
namespace SC.Rigidity.Pair
open scoped InnerProductSpace
open Finset
variable {d : ℕ} (p : Pair d)

def M : (Idx d → ℝ) →ₗ[ℝ] (Idx d → ℝ) where
  toFun a i := w d * a i - ∑ j, p.E i j * a j
  map_add' a b := by
    funext i
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
    ring
  map_smul' t a := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, mul_sum,
      mul_left_comm t]

/-- A simultaneous quadratic estimate for the rows. -/
lemma control (hsmall : p.r * p.B₀ ≤ 0.0000205) (a b : Idx d → ℝ)
    (ha : ∀ i, 0 ≤ a i)
    (h : ∀ i, w d * a i ≤ b i + ∑ j, |p.E i j| * a j) :
    (∑ i, a i ^ 2) ≤ 4 * ∑ i, b i ^ 2 := by
  have h1 : (∑ i, (0.99:ℝ)^2 * a i^2) ≤
      ∑ i, (2 * b i^2 + 2 * ((∑ j, p.E i j ^ 2) * ∑ j, a j ^ 2)) := by
    apply sum_le_sum
    intro i _
    have hi := (mul_le_mul_of_nonneg_right p.w_low (ha i)).trans (h i)
    have hi' := pow_le_pow_left₀ (mul_nonneg (by norm_num) (ha i)) hi 2
    have hc := sum_mul_sq_le_sq_mul_sq univ (fun j => |p.E i j|) a
    simp only [sq_abs] at hc
    linarith only [hi', hc, sq_nonneg (b i - ∑ j, |p.E i j| * a j)]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← sum_mul] at h1
  have hnn : 0 ≤ ∑ i, a i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h2 := mul_le_mul_of_nonneg_right (p.E_sq hsmall) hnn
  unfold sqMass at h2
  linarith only [h1, hnn, h2]

lemma M_surj (hsmall : p.r * p.B₀ ≤ 0.0000205) : Function.Surjective p.M := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  have h : ∀ i, w d * |a i| ≤ 0 + ∑ j, |p.E i j| * |a j| := by
    intro i
    have hi := congrFun ha i
    change w d * a i - ∑ j, p.E i j * a j = 0 at hi
    rw [zero_add, ← abs_of_nonneg (show 0 ≤ w d by linarith [p.w_low]),
      ← abs_mul, sub_eq_zero.mp hi]
    simpa only [abs_mul] using abs_sum_le_sum_abs (fun j => p.E i j * a j) univ
  have hsq := p.control hsmall (fun i => |a i|) (fun _ => 0) (fun _ => abs_nonneg _) h
  simp only [sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero,
    mul_zero] at hsq
  funext i
  have hi : a i^2 ≤ ∑ j, a j^2 :=
    single_le_sum (f := fun j => a j^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  change a i = 0
  nlinarith

/-- L = ωM⁻¹ − I, presented as a system of equations. -/
def Solves (L : Matrix (Idx d) (Idx d) ℝ) : Prop :=
  ∀ i j, w d * L i j = p.E i j + ∑ k, p.E i k * L k j

lemma exists_L (hsmall : p.r * p.B₀ ≤ 0.0000205) :
    ∃ L : Matrix (Idx d) (Idx d) ℝ, p.Solves L := by
  choose f hf using fun j => p.M_surj hsmall (fun i => p.E i j)
  refine ⟨Matrix.of fun i j => f j i, fun i j => ?_⟩
  exact sub_eq_iff_eq_add.mp (congrFun (hf j) i)

lemma L_row {L : Matrix (Idx d) (Idx d) ℝ} (hL : p.Solves L) (i : Idx d) :
    w d * row L i ≤ row p.E i + ∑ k, |p.E i k| * row L k := by
  unfold row
  simp only [mul_sum]
  rw [sum_comm (f := fun k j => |p.E i k| * |L k j|), ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [← abs_of_nonneg (show 0 ≤ w d by linarith [p.w_low]), ← abs_mul, hL]
  refine (abs_add_le _ _).trans <| add_le_add_right ?_ _
  simpa only [abs_mul] using abs_sum_le_sum_abs (fun k => p.E i k * L k j) univ

lemma L_mass (hsmall : p.r * p.B₀ ≤ 0.0000205)
    {L : Matrix (Idx d) (Idx d) ℝ} (hL : p.Solves L) :
    mass L ≤ 140 * p.B₀ := by
  have h1 := p.control hsmall (row L) (row p.E) (row_nn L) (p.L_row hL)
  have h2 := sum_le_sum (s := univ) fun i _ => p.L_row hL i
  rw [← mul_sum, sum_add_distrib, sum_comm (f := fun i k => |p.E i k| * row L k)] at h2
  simp only [← sum_mul] at h2
  change w d * mass L ≤ mass p.E + ∑ i, col p.E i * row L i at h2
  have h3 : (∑ i, col p.E i * row L i) ≤
      ∑ i, ((col p.E i)^2 + (row L i)^2 / 4) := by
    refine sum_le_sum fun i _ => ?_
    nlinarith [sq_nonneg (2 * col p.E i - row L i)]
  rw [sum_add_distrib, ← sum_div] at h3
  have hnn : 0 ≤ mass L := sum_nonneg fun i _ => row_nn L i
  linarith only [h1, h2, h3, p.E_mass, p.marginals, p.B₀_nn,
    mul_le_mul_of_nonneg_right p.w_low hnn]

end SC.Rigidity.Pair
