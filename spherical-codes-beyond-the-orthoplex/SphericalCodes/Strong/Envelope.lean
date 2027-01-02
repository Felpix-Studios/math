import SphericalCodes.Strong.Norms
import SphericalCodes.Limit.Defs

/-!
# A common upper bound for the absolute entries

Average the original signed inequalities in two different ways. The
resulting upper bound controls the squared norm of the difference
block and the squared distance of the absolute mixed block.
-/

noncomputable section
open scoped Topology RealInnerProductSpace
open Filter SC.Kernel
namespace SC.Limit

variable {k m : ℕ}

lemma lift_const (hm : 0 < m) (c : ℝ) :
    lift (Matrix.of fun (_ _ : Fin m) => c) = ((m:ℝ)*c) • J := by
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have he : (Matrix.of fun (_ _ : Fin m) => c) = ((m:ℝ)*c) • compress m J := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply,smul_eq_mul,compress,J_apply,
      real_inner_smul_right,real_inner_comm (e m j) one,e_one]
    rw [← mul_inv,Real.mul_self_sqrt hp.le]
    field_simp
  have hj : P m * J * P m = J := by
    apply ContinuousLinearMap.ext
    intro x
    rw [mul_apply_eq_comp,mul_apply_eq_comp,J_apply,J_apply,map_smul,P_one hm,← P_inner,
      P_one hm]
  rw [he,lift_smul,lift_compress,hj]

lemma hs_J : HS J := by
  have h := (lift_fin (Matrix.of fun (_ _ : Fin 1) => (1:ℝ))).hs
  simpa only [lift_const (by decide : 0 < 1), Nat.cast_one,one_mul,one_smul] using h

namespace Sample

variable (Z : Sample k)

def envelopeMat : Mat Z.m := Matrix.of fun i j =>
  Z.s + Blocks.common Z.Y i j - Blocks.K Z.Y i j

def envelope : Op := lift Z.envelopeMat

lemma envelope_eq (hm : 0 < Z.m) :
    Z.envelope = ((Z.m:ℝ)*Z.s) • J + Z.err - Z.K := by
  have he : Z.envelopeMat = Matrix.of (fun _ _ => Z.s) + Blocks.common Z.Y - Blocks.K Z.Y := rfl
  rw [envelope,he,lift_sub,lift_add,lift_const hm]
  rfl

lemma envelope_bounds (hs : 0 ≤ Z.s) (i j : Fin Z.m) :
    |Blocks.D Z.Y i j| ≤ Z.envelopeMat i j ∧ |Blocks.A Z.Y i j| ≤ Z.envelopeMat i j := by
  have h₁ := Blocks.four_le Z.Y Z.code hs i j (σ := 1) (τ := 1) (by norm_num) (by norm_num)
  have h₂ := Blocks.four_le Z.Y Z.code hs i j (σ := 1) (τ := -1) (by norm_num) (by norm_num)
  have h₃ := Blocks.four_le Z.Y Z.code hs i j (σ := -1) (τ := 1) (by norm_num) (by norm_num)
  have h₄ := Blocks.four_le Z.Y Z.code hs i j (σ := -1) (τ := -1) (by norm_num) (by norm_num)
  have he : Blocks.error Z.Y i j ≤ Blocks.common Z.Y i j := by
    rw [Blocks.common, Matrix.of_apply]
    linarith [Blocks.error_nn Z.Y hs i j,
      abs_nonneg (Blocks.K Z.Y i j - Blocks.clip Z.s (Blocks.K Z.Y i j))]
  rw [envelopeMat,Matrix.of_apply]
  constructor <;> rw [abs_le] <;> constructor <;> linarith

lemma D_upper (hs : 0 ≤ Z.s) : hsSq Z.D ≤ hsSq Z.envelope := by
  rw [D,envelope,hsSq_lift,hsSq_lift]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact sq_le_sq.mpr ((Z.envelope_bounds hs i j).1.trans (le_abs_self _))

lemma absA_distance (hs : 0 ≤ Z.s) :
    hsSq (Z.absA - Z.envelope) ≤ hsSq Z.envelope - hsSq Z.A := by
  rw [absA,envelope,A,← lift_sub,hsSq_lift,hsSq_lift,hsSq_lift,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.sub_apply,Matrix.map_apply]
  have hx := (Z.envelope_bounds hs i j).2
  nlinarith [mul_le_mul_of_nonneg_left hx (abs_nonneg (Blocks.A Z.Y i j)),sq_abs (Blocks.A Z.Y i j)]

end Sample
end SC.Limit
