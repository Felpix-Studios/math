import SphericalCodes.Fixed.Cells

/-!
# The signed identity and bounds for concentrated coefficients

The two plus signs select one endpoint per pair. In the compression
argument these columns will be used for the directions projected away.
The two-sided estimate for the residual uses the positivity of the
center Gram, with no estimate for its individual negative entries.
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators Classical
open Finset
namespace SC.Fixed

section Forms

variable {I : Type} [Fintype I]

def form (B : I → I → ℝ) (f g : I → ℝ) :=
  𝔼 i, f i * (𝔼 j, B i j * g j)

lemma form_eq (B : I → I → ℝ) (f g : I → ℝ) :
    form B f g = 𝔼 i, 𝔼 j, B i j * (f i * g j) := by
  simp only [form, mul_expect]
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
  ring

lemma form_add_left (B : I → I → ℝ) (f g z : I → ℝ) :
    form B (f + g) z = form B f z + form B g z := by
  simp [form, add_mul, expect_add_distrib]

lemma form_add_right (B : I → I → ℝ) (f g z : I → ℝ) :
    form B z (f + g) = form B z f + form B z g := by
  simp [form, mul_add, expect_add_distrib]

lemma form_neg_right (B : I → I → ℝ) (f g : I → ℝ) :
    form B f (-g) = -form B f g := by
  simp [form, expect_neg_distrib]

lemma form_mono {B D : I → I → ℝ} {f g : I → ℝ}
    (h : ∀ i j, B i j ≤ D i j) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    form B f g ≤ form D f g :=
  avg_mono fun i => mul_le_mul_of_nonneg_left
    (avg_mono fun j => mul_le_mul_of_nonneg_right (h i j) (hg j)) (hf i)

lemma form_abs {B D : I → I → ℝ} (f g : I → ℝ)
    (h : ∀ i j, |B i j| ≤ D i j) :
    |form B f g| ≤ form D (fun i => |f i|) (fun j => |g j|) := by
  rw [form_eq, form_eq]
  refine (abs_expect_le _ _).trans (avg_mono fun i =>
    (abs_expect_le _ _).trans (avg_mono fun j => ?_))
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (h i j) (by positivity)

lemma form_sub (B D : I → I → ℝ) (f g : I → ℝ) :
    form (fun i j => B i j - D i j) f g = form B f g - form D f g := by
  simp [form, sub_mul, mul_sub, expect_sub_distrib]

lemma form_scale (a : ℝ) (B : I → I → ℝ) (f g : I → ℝ) :
    form (fun i j => a * B i j) f g = a * form B f g := by
  rw [form_eq, form_eq]
  simp only [mul_assoc, mul_expect]

end Forms

namespace Approx

variable {h : ℕ} {c C ε : ℝ} (A : Approx h c C ε)

abbrev J := Fin A.m
abbrev V := EuclideanSpace ℝ (Fin A.d)
instance nonempty : Nonempty A.J := ⟨⟨0, A.mpos⟩⟩

def U (i : A.J) : A.V := (2 : ℝ)⁻¹ • (A.x i true + A.x i false)

def gram (X Y : A.J → A.V) (i j : A.J) := (A.m : ℝ) * ⟪X i, Y j⟫

def delta (v : A.J → ℝ) (i j : A.J) : ℝ :=
  if i = j then (A.m : ℝ) * v i else 0

def B (a b : Bool) (i j : A.J) :=
  (A.m : ℝ) * ⟪A.x i a, A.x j b⟫ - A.delta (fun _ => sign a * sign b) i j

def R (i j : A.J) := c * A.t i * A.t j + A.delta A.e i j

def K := A.gram A.U A.U

def combine (x : A.J → A.V) : (A.J → ℝ) →ₗ[ℝ] A.V where
  toFun f := (Real.sqrt A.m)⁻¹ • ∑ i, f i • x i
  map_add' f g := by simp [add_smul, sum_add_distrib, smul_add]
  map_smul' a f := by simp [mul_smul, smul_sum, smul_comm (√↑A.m)⁻¹ a]

def Y (a : Bool) := A.combine (fun i => A.x i a)

lemma mpos_real : 0 < (A.m : ℝ) := by exact_mod_cast A.mpos

lemma delta_form (v f g : A.J → ℝ) :
    form (A.delta v) f g = 𝔼 i, v i * (f i * g i) := by
  rw [form_eq]
  refine expect_congr rfl fun i _ => ?_
  have := A.mpos_real
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  simp only [delta, ite_mul, zero_mul, Fintype.sum_ite_eq]
  field_simp

lemma combine_inner (X Y : A.J → A.V) (f g : A.J → ℝ) :
    ⟪A.combine X f, A.combine Y g⟫ = form (A.gram X Y) f g := by
  rw [form_eq]
  have h := A.mpos_real
  have hsq := Real.sq_sqrt h.le
  have hsp := Real.sqrt_pos.mpr h
  simp only [combine, LinearMap.coe_mk, AddHom.coe_mk, real_inner_smul_left,
    real_inner_smul_right, sum_inner, inner_sum, gram,
    Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  simp only [div_eq_mul_inv, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  field_simp
  rw [hsq]
  ring

lemma Y_inner (a b : Bool) (f g : A.J → ℝ) :
    ⟪A.Y a f, A.Y b g⟫ =
      form (A.B a b) f g + sign a * sign b * (𝔼 i, f i * g i) := by
  rw [Y, Y, combine_inner]
  change _ = form (fun i j => (A.m : ℝ) * ⟪A.x i a, A.x j b⟫ -
      A.delta (fun _ => sign a * sign b) i j) f g + _
  rw [form_sub, delta_form, ← mul_expect, sub_add_cancel]
  rfl

lemma B_le (hc : 0 ≤ c) (a b : Bool) (i j : A.J) : A.B a b i j ≤ A.R i j := by
  have hm := A.mpos_real
  have hi := A.tge i
  by_cases e : i = j
  · subst j
    simp only [B, R, delta, ite_true, ← mul_sub]
    have : 0 ≤ A.t i := by linarith
    apply le_add_of_nonneg_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (A.diag i a b)) hm.le
  · simp only [B, R, delta, if_neg e, sub_zero, add_zero]
    have := mul_le_mul_of_nonneg_left (A.offdiag i j e a b) hm.le
    rwa [show (A.m : ℝ) * (c / A.m * A.t i * A.t j) = c * A.t i * A.t j by field_simp] at this

lemma K_eq (i j : A.J) :
    4 * A.K i j = A.B true true i j + A.B true false i j +
      A.B false true i j + A.B false false i j := by
  simp only [K, gram, U, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_add_right, B, delta, sign]
  by_cases he : i = j <;> norm_num [he] <;> ring

lemma K_le (hc : 0 ≤ c) (i j : A.J) : A.K i j ≤ A.R i j := by
  linarith [A.K_eq i j, A.B_le hc true true i j, A.B_le hc true false i j,
    A.B_le hc false true i j, A.B_le hc false false i j]

lemma B_abs (hc : 0 ≤ c) (a b : Bool) (i j : A.J) :
    |A.B a b i j| ≤ 5 * A.R i j - 4 * A.K i j := by
  rw [abs_le]
  have hR : 0 ≤ A.R i j := by
    have hi : 0 ≤ A.t i := le_trans zero_le_one (A.tge i)
    have hj : 0 ≤ A.t j := le_trans zero_le_one (A.tge j)
    have he := A.enonneg i
    unfold R delta
    split <;> positivity
  constructor
  · cases a <;> cases b <;> linarith [A.K_eq i j, A.B_le hc true true i j,
      A.B_le hc true false i j, A.B_le hc false true i j, A.B_le hc false false i j]
  · linarith [A.B_le hc a b i j, A.K_le hc i j]

end Approx
end SC.Fixed
