import SphericalCodes.Fixed.Moments

/-!
# The four inequalities of a table

Write each pair as its center plus or minus its half-difference. We
keep the diagonal in every sum. In particular the bound on the centers
holds pointwise, including on the diagonal.
-/

noncomputable section
open scoped RealInnerProductSpace Classical
open Finset
namespace SC.Fixed.Table

variable {h : ℕ} {c : ℝ} (T : Table h c)

def U (i : T.I) := (2 : ℝ)⁻¹ • (T.x i true + T.x i false)
def W (i : T.I) := (2 : ℝ)⁻¹ • (T.x i true - T.x i false)
def K (i j : T.I) := ⟪T.U i,T.U j⟫
def H (i j : T.I) := c - T.K i j
def A (i j : T.I) := ⟪T.U i,T.W j⟫
def D (i j : T.I) := (if i = j then (T.p i)⁻¹ else 0) - ⟪T.W i,T.W j⟫

lemma K_symm (i j : T.I) : T.K i j = T.K j i := real_inner_comm _ _
lemma H_symm (i j : T.I) : T.H i j = T.H j i := by rw [H,H,T.K_symm]

lemma K_positive (f : T.I → ℝ) :
    0 ≤ T.E2 (fun i j => T.K i j * (f i * f j)) := T.gram_positive T.U f

lemma mean_K : 0 ≤ T.E2 T.K := by
  simpa using T.K_positive (fun _ => 1)

lemma mean_H : T.E2 T.H = T.E2 (fun _ _ => c) - T.E2 T.K := T.sub₂ _ _

lemma signed (a b : Bool) (i j : T.I) :
    sign a * T.A j i + sign b * T.A i j ≤ T.H i j + sign a * sign b * T.D i j := by
  have hi : T.x i a = T.U i + sign a • T.W i := by
    cases a <;> norm_num [U,W,sign] <;> module
  have hj : T.x j b = T.U j + sign b • T.W j := by
    cases b <;> norm_num [U,W,sign] <;> module
  have ht := T.bound i j a b
  rw [hi,hj,inner_add_left,inner_add_right,inner_add_right,real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm (T.U j) (T.W i)] at ht
  unfold A H K D
  by_cases he : i = j <;> simp only [he,ite_true,ite_false,div_eq_mul_inv] at * <;> linarith

lemma plus (i j : T.I) : |T.A i j + T.A j i| ≤ T.H i j + T.D i j := by
  have h₁ := T.signed true true i j
  have h₂ := T.signed false false i j
  norm_num [sign] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith

lemma minus (i j : T.I) : |T.A i j - T.A j i| ≤ T.H i j - T.D i j := by
  have h₁ := T.signed true false i j
  have h₂ := T.signed false true i j
  norm_num [sign] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith

lemma D_le (i j : T.I) : |T.D i j| ≤ T.H i j := by
  rw [abs_le]
  constructor <;> linarith [(abs_nonneg _).trans (T.plus i j),
    (abs_nonneg _).trans (T.minus i j)]

lemma A_le (i j : T.I) : |T.A i j| ≤ T.H i j := by
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (T.plus i j), abs_le.mp (T.minus i j)]

lemma H_nonneg (i j : T.I) : 0 ≤ T.H i j := (abs_nonneg _).trans (T.D_le i j)

lemma U_bound (i : T.I) : ‖T.U i‖^2 ≤ c := by
  rw [← real_inner_self_eq_norm_sq]
  exact sub_nonneg.mp (T.H_nonneg i i)

lemma K_abs (i j : T.I) : |T.K i j| ≤ c := by
  apply (abs_real_inner_le_norm _ _).trans
  nlinarith [T.U_bound i, T.U_bound j, sq_nonneg (‖T.U i‖ - ‖T.U j‖)]

lemma H_upper (i j : T.I) : T.H i j ≤ 2 * c := by
  unfold H
  linarith [abs_le.mp (T.K_abs i j)]

lemma U_diff (i j : T.I) : ‖T.U i - T.U j‖^2 ≤ 2 * T.H i j := by
  rw [norm_sub_sq_real]
  unfold H K
  linarith [T.U_bound i, T.U_bound j]

lemma delta_row (i : T.I) (f : T.I → ℝ) :
    T.E (fun j => (if i = j then (T.p i)⁻¹ else 0) * f j) = f i := by
  simp [E,ite_mul,mul_ite,← mul_assoc,(T.pos i).ne']

lemma vec_W (f : T.I → ℝ) :
    ‖T.vec T.W f‖^2 = T.E (fun i => f i ^ 2) -
      T.E2 (fun i j => T.D i j * (f i * f j)) := by
  rw [← real_inner_self_eq_norm_sq, T.vec_inner]
  simp only [D, sub_mul, T.sub, sub_sub_cancel, E2, T.delta_row, sq]

lemma W_upper (hc : 0 ≤ c) (v : T.V) :
    T.E (fun i => ⟪v,T.W i⟫^2) ≤ (1+2*c)*‖v‖^2 := by
  let f i := ⟪v,T.W i⟫
  let m := T.E (fun i => f i ^ 2)
  have hm : 0 ≤ m := T.nonneg fun _ => sq_nonneg _
  have hh : T.E2 (fun i j => T.D i j * (f i * f j)) ≥ -2*c*m := by
    have he : T.E2 (fun i j => |f i| * |f j|) ≤ m := by
      rw [T.product, ← sq]
      simpa [sq_abs] using T.sq_E (fun i => |f i|)
    have hh : |T.E2 (fun i j => T.D i j * (f i * f j))| ≤ 2*c*m := by
      refine (T.abs_E2 _).trans ((T.mono₂ (g := fun i j => 2*c*(|f i| * |f j|)) ?_).trans ?_)
      · intro i j
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right ((T.D_le i j).trans (T.H_upper i j)) (by positivity)
      · rw [T.scale₂]
        exact mul_le_mul_of_nonneg_left he (by positivity)
    linarith [abs_le.mp hh]
  have hv : ‖T.vec T.W f‖^2 ≤ (1+2*c)*m := by
    rw [T.vec_W]
    change m - _ ≤ _
    linarith
  have hinner : ⟪v,T.vec T.W f⟫ = m := by simp [T.left_inner_vec, m,f,sq]
  have hs : m^2 ≤ ‖v‖^2 * ‖T.vec T.W f‖^2 := by
    rw [← hinner, ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  change m ≤ _
  rcases hm.eq_or_lt with he|hp
  · rw [← he]; positivity
  exact le_of_mul_le_mul_right (by
    nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg ‖v‖)]) hp

end SC.Fixed.Table
