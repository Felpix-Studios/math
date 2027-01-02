import SphericalCodes.Pairing.Project
import SphericalCodes.Fixed.Setup

/-!
# Controlling and reindexing the projected endpoints

The error on a diagonal two-by-two block is bounded by a constant
times the original centre energy plus a common term b s².
-/

noncomputable section
open EndStatement Submodule Finset
open scoped RealInnerProductSpace
namespace SC.Projected
variable {d n m b : ℕ} {s δ : ℝ} {x : Fin n → Space d}
variable {P : Pairing x δ m b} (A : Projected P s)

def reduced (i : Fin m) (a : Bool) : Space (Module.finrank ℝ A.Rᗮ) :=
  (stdOrthonormalBasis ℝ A.Rᗮ).repr
    ⟨P.endpoint i a - A.R.starProjection (P.endpoint i a),
      sub_starProjection_mem_orthogonal _⟩

theorem ip (i j : Fin m) (a a' : Bool) :
    ⟪A.reduced i a, A.reduced j a'⟫ =
    ⟪P.endpoint i a - A.R.starProjection (P.endpoint i a),
      P.endpoint j a' - A.R.starProjection (P.endpoint j a')⟫ := by
  unfold reduced
  rw [LinearIsometryEquiv.inner_map_map]
  rfl

theorem residual (R : Submodule ℝ (Space d)) (u v : Space d) :
    ⟪u - R.starProjection u, v - R.starProjection v⟫ =
    ⟪u,v⟫ - ⟪R.starProjection u, R.starProjection v⟫ := by
  have hh : ⟪R.starProjection u, v - R.starProjection v⟫ = 0 :=
    (mem_orthogonal _ _).mp (sub_starProjection_mem_orthogonal v) _ (R.starProjection_apply_mem _)
  rw [inner_sub_right,sub_eq_zero] at hh
  rw [Selection.Block.inner_remove,inner_sub_left,hh]

theorem point (i : Fin m) (a : Bool) :
    ‖A.R.starProjection (P.endpoint i a)‖^2 ≤ 202 * (‖P.U i‖^2 + b*s^2) := by
  have hn : ‖A.R.starProjection (P.endpoint i a)‖ ≤ ‖P.U i‖ + ‖A.R.starProjection (P.W i)‖ := by
    refine le_trans ?_ (add_le_add_left (A.R.norm_starProjection_apply_le (P.U i)) _)
    cases a
    · rw [show P.endpoint i false = P.U i - P.W i by
            change P.Y i = _; unfold Pairing.U Pairing.W; module, map_sub]
      exact norm_sub_le _ _
    · rw [show P.endpoint i true = P.U i + P.W i by
            change P.X i = _; unfold Pairing.U Pairing.W; module, map_add]
      exact norm_add_le _ _
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hn 2, A.loss i,
    sq_nonneg (‖P.U i‖ - ‖A.R.starProjection (P.W i)‖),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) (sq_nonneg s)]

theorem diag (h : Code x s) (i : Fin m) (a a' : Bool) :
    |⟪A.reduced i a, A.reduced i a'⟫ - Fixed.sign a * Fixed.sign a'| ≤
      204 * (‖P.U i‖^2 + b*s^2) := by
  let f := fun r => A.R.starProjection (P.endpoint i r)
  have hproj : |⟪f a,f a'⟫| ≤ 202 * (‖P.U i‖^2+b*s^2) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have ha : ‖f a‖^2 ≤ _ := A.point i a
    have ha' : ‖f a'‖^2 ≤ _ := A.point i a'
    nlinarith only [ha,ha',sq_nonneg (‖f a‖ - ‖f a'‖)]
  rw [ip, residual, P.ee h, sub_right_comm]
  apply (abs_sub _ _).trans
  have h0 : |(if a = a' then (1:ℝ) else 2 * ‖P.U i‖ ^ 2 - 1) -
        Fixed.sign a * Fixed.sign a'| ≤ 2 * ‖P.U i‖^2 := by
    cases a <;> cases a' <;> norm_num [Fixed.sign]
  exact (add_le_add h0 hproj).trans (by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) (sq_nonneg s)])

theorem tbound :
    (∑ i, (A.t i-1)^2) ≤ 800 * m * (b*s)^2 + 80*b * ∑ i, ‖P.U i‖^2 := by
  have hle (i) : (A.t i-1)^2 ≤ 800 * (b*s)^2 + 80*b*‖P.U i‖^2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm A.v (P.U i)) 2
    rw [sq_abs, mul_pow] at h1
    have h2 := mul_le_mul_of_nonneg_right A.vle (sq_nonneg ‖P.U i‖)
    have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ A.Mnn A.Mle 2) (sq_nonneg s)
    rw [A.teq]
    nlinarith only [h1,h2,h3,sq_nonneg (s*A.M + ⟪A.v,P.U i⟫)]
  refine (sum_le_sum (s := univ) fun i _ => hle i).trans_eq ?_
  rw [sum_add_distrib, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul, ←mul_sum]
  ring
end SC.Projected
