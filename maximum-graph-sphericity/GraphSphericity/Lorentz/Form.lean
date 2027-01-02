import EndStatement
import Mathlib

/-! # The lift and its Lorentz form

The form is nonnegative on the kernel of the last coordinate. Subtracting
a suitable multiple of a timelike vector therefore gives the cone and
orthogonality tests without changing coordinates.
-/

noncomputable section
namespace GS.Lorentz
open EndStatement Finset
open scoped RealInnerProductSpace

abbrev V (D : ℕ) := Space D × ℝ × ℝ

variable {D : ℕ}

def T (x : V D) : ℝ := x.2.2

def B (x y : V D) : ℝ :=
  2 * ⟪x.1,y.1⟫ + x.2.1*T y + y.2.1*T x + T x*T y

def lift (x : Space D) : V D := (x,-‖x‖^2,1)

def light (D : ℕ) : V D := (0,-1,0)

lemma B_comm (x y : V D) : B x y = B y x := by
  rw [B,B,real_inner_comm]; ring

@[simp] lemma T_lift (x : Space D) : T (lift x) = 1 := rfl
@[simp] lemma T_light (D : ℕ) : T (light D) = 0 := rfl
@[simp] lemma T_zero : T (0 : V D) = 0 := rfl
@[simp] lemma T_smul (r : ℝ) (x : V D) : T (r • x) = r * T x := rfl
@[simp] lemma T_add (x y : V D) : T (x+y) = T x + T y := rfl
@[simp] lemma T_sub (x y : V D) : T (x-y) = T x - T y := rfl
@[simp] lemma T_neg (x : V D) : T (-x) = -T x := rfl

@[simp] lemma B_zero (x : V D) : B 0 x = 0 := by simp [B]
@[simp] lemma B_zero' (x : V D) : B x 0 = 0 := by simp [B]
@[simp] lemma B_light (x : V D) : B (light D) x = -T x := by
  simp [B,light,T]

lemma B_add (x y z : V D) : B (x+y) z = B x z + B y z := by
  simp only [B,Prod.fst_add,Prod.snd_add,T_add,inner_add_left]; ring

lemma B_add' (x y z : V D) : B x (y+z) = B x y + B x z := by
  rw [B_comm,B_add,B_comm y,B_comm z]

lemma B_smul (r : ℝ) (x y : V D) : B (r • x) y = r * B x y := by
  simp only [B,Prod.smul_fst,Prod.smul_snd,T_smul,real_inner_smul_left,smul_eq_mul]; ring

lemma B_smul' (r : ℝ) (x y : V D) : B x (r • y) = r * B x y := by
  rw [B_comm,B_smul,B_comm y]

@[simp] lemma B_neg (x y : V D) : B (-x) y = -B x y := by
  simpa using B_smul (-1) x y
@[simp] lemma B_neg' (x y : V D) : B x (-y) = -B x y := by
  rw [B_comm,B_neg,B_comm y]

lemma B_sub (x y z : V D) : B (x-y) z = B x z - B y z := by
  rw [sub_eq_add_neg,B_add,B_neg,sub_eq_add_neg]
lemma B_sub' (x y z : V D) : B x (y-z) = B x y - B x z := by
  rw [B_comm,B_sub,B_comm y,B_comm z]

lemma B_lift (x y : Space D) : B (lift x) (lift y) = 1 - dist x y ^ 2 := by
  rw [dist_eq_norm_sub,norm_sub_sq_real]
  simp [B,lift,T]; ring

@[simp] lemma B_lift_self (x : Space D) : B (lift x) (lift x) = 1 := by
  simp [B_lift]

def dot (x : V D) : V D →ₗ[ℝ] ℝ where
  toFun y := B y x
  map_add' y z := B_add y z x
  map_smul' r y := B_smul r y x

def time (D : ℕ) : V D →ₗ[ℝ] ℝ where
  toFun := T
  map_add' := T_add
  map_smul' := T_smul

lemma flat {x : V D} (h : T x = 0) : 0 ≤ B x x := by
  simp [B,h]

lemma compare (x y : V D) :
    0 ≤ T y ^ 2 * B x x - 2*T x*T y*B x y + T x ^ 2 * B y y := by
  have h := flat (x := T y • x - T x • y) (by simp [mul_comm])
  simp only [B_sub,B_smul,B_sub',B_smul',B_comm y x] at h
  linarith

lemma future_negative {x y : V D} (hx : B x x < 0) (tx : 0 < T x)
    (hy : B y y ≤ 0) (ty : 0 < T y) : B x y < 0 := by
  by_contra! h
  have h₁ := mul_neg_of_pos_of_neg (sq_pos_of_pos ty) hx
  have h₂ := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (T x)) hy
  have h₃ : 0 ≤ 2*T x*T y*B x y := by positivity
  linarith only [h₁,h₂,h₃,compare x y]

lemma orth_nonneg {f x : V D} (hf : B f f < 0) (ho : B x f = 0) :
    0 ≤ B x x := by
  have ht : T f ≠ 0 := fun h => hf.not_ge (flat h)
  have h := compare x f
  rw [ho,mul_zero,sub_zero] at h
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_ne_zero ht)
  linarith only [h,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (T x)) hf.le]

lemma dim (D : ℕ) : Module.finrank ℝ (V D) = D+2 := by
  simp [V,Space,Module.finrank_prod]

end GS.Lorentz
