import SphericalCodes.Fixed.Table

/-! # Uniform normalization estimates for equal-weight tables -/

noncomputable section
namespace SC.Repeat
open SC.Fixed Finset
open scoped RealInnerProductSpace Classical

variable {h m : ℕ} {c : ℝ} (T : Table h c) (ι : Fin m ≃ T.I)

/-- The four signed entries of the limit kernel. -/
def signed (i j : T.I) (a b : Bool) :=
  T.K i j + sign a * T.A j i + sign b * T.A i j - sign a * sign b * T.D i j

theorem signed_eq (i j : T.I) (a b : Bool) :
    signed T i j a b =
      ⟪T.x i a,T.x j b⟫ - if i = j then sign a * sign b / T.p i else 0 := by
  have hx (i : T.I) (a : Bool) : T.x i a = T.U i + sign a • T.W i := by
    cases a <;> norm_num [Table.U,Table.W,sign] <;> module
  rw [hx,hx,inner_add_left,inner_add_right,inner_add_right,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
    real_inner_comm (T.U j) (T.W i)]
  unfold signed Table.K Table.D Table.A
  split <;> ring

theorem signed_bound (i j : T.I) (a b : Bool) : |signed T i j a b| ≤ 7*c := by
  have h1 := abs_le.mp (T.K_abs i j)
  have h2 := abs_le.mp ((T.A_le i j).trans (T.H_upper i j))
  have h3 := abs_le.mp ((T.A_le j i).trans (T.H_upper j i))
  have h4 := abs_le.mp ((T.D_le i j).trans (T.H_upper i j))
  cases a <;> cases b <;> norm_num [signed,sign,abs_le] <;> constructor <;> linarith

variable {T ι}

theorem entry (hp : ∀ i, T.p (ι i) = (m:ℝ)⁻¹) (i j : Fin m) (a b : Bool) :
    ⟪T.x (ι i) a,T.x (ι j) b⟫ =
      signed T (ι i) (ι j) a b + (if i = j then sign a * sign b * m else 0) := by
  rw [signed_eq]
  simp only [ι.injective.eq_iff,hp,div_inv_eq_mul,sub_add_cancel]

theorem self_bound (hp : ∀ i, T.p (ι i) = (m:ℝ)⁻¹) (i : Fin m) (a : Bool) :
    |‖T.x (ι i) a‖^2 - m| ≤ 7*c := by
  rw [← real_inner_self_eq_norm_sq, entry hp, if_pos rfl, sign_sq, one_mul, add_sub_cancel_right]
  exact signed_bound _ _ _ _ _

theorem product_bound (hp : ∀ i, T.p (ι i) = (m:ℝ)⁻¹) (i j : Fin m) (a b : Bool) :
    |‖T.x (ι i) a‖ * ‖T.x (ι j) b‖ - m| ≤ 7*c := by
  have h := abs_le.mp (self_bound hp i a)
  have h' := abs_le.mp (self_bound hp j b)
  rw [abs_le]
  rcases le_total ‖T.x (ι i) a‖ ‖T.x (ι j) b‖ with ht|ht
  · constructor <;> nlinarith [mul_le_mul_of_nonneg_left ht (norm_nonneg (T.x (ι i) a)),
      mul_le_mul_of_nonneg_right ht (norm_nonneg (T.x (ι j) b))]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left ht (norm_nonneg (T.x (ι i) a)),
    mul_le_mul_of_nonneg_right ht (norm_nonneg (T.x (ι j) b))]

/-- Normalized endpoints in the table's own ambient space. -/
def point (T : Table h c) (ι : Fin m ≃ T.I) (i : Fin m) (a : Bool) : T.V :=
  ‖T.x (ι i) a‖⁻¹ • T.x (ι i) a

variable (hc : 0 ≤ c) (hm : 14*c < m) (hp : ∀ i, T.p (ι i) = (m:ℝ)⁻¹)

include hc hm hp

theorem point_self (i : Fin m) (a : Bool) :
    ⟪point T ι i a,point T ι i a⟫ = 1 := by
  have h : 0 < ‖T.x (ι i) a‖ := by
    nlinarith [norm_nonneg (T.x (ι i) a), (abs_le.mp (self_bound hp i a)).1]
  rw [point,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
  field_simp

omit hc in
theorem point_identity (i j : Fin m) (a b : Bool) :
    ‖T.x (ι i) a‖ * ‖T.x (ι j) b‖ * ⟪point T ι i a,point T ι j b⟫ =
      ⟪T.x (ι i) a,T.x (ι j) b⟫ := by
  have h : 0 < ‖T.x (ι i) a‖ * ‖T.x (ι j) b‖ := by
    linarith only [(abs_le.mp (product_bound hp i j a b)).1,hm,Nat.cast_nonneg (α := ℝ) m]
  rw [point,point,real_inner_smul_left,real_inner_smul_right,← mul_assoc _ _ ⟪_,_⟫,
    ← mul_inv,mul_inv_cancel_left₀ h.ne']

theorem point_upper (i j : Fin m) (a b : Bool) (hij : (i,a) ≠ (j,b)) :
    ⟪point T ι i a,point T ι j b⟫ ≤ c / (m-7*c) := by
  have h : ⟪T.x (ι i) a,T.x (ι j) b⟫ ≤ c := by
    refine (T.bound _ _ _ _).trans (add_le_of_nonpos_right ?_)
    split
    next he =>
      have hab : a ≠ b := fun h => hij (Prod.ext (ι.injective he) h)
      have hn : sign a * sign b = -1 := by cases a <;> cases b <;> simp_all [sign]
      rw [hn]
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (T.pos _).le
    exact le_rfl
  have hp' : (m:ℝ)-7*c ≤ ‖T.x (ι i) a‖ * ‖T.x (ι j) b‖ := by
    linarith only [(abs_le.mp (product_bound hp i j a b)).1]
  have hd : 0 < (m:ℝ)-7*c := by linarith
  rw [← point_identity hm hp] at h
  exact ((le_div_iff₀' (hd.trans_le hp')).mpr h).trans (div_le_div_of_nonneg_left hc hd hp')

theorem point_close (i : Fin m) :
    1 + ⟪point T ι i true,point T ι i false⟫ ≤ 28*c/m := by
  let a := ‖T.x (ι i) true‖ * ‖T.x (ι i) false‖
  have ha : |a-m| ≤ 7*c := product_bound hp i i _ _
  have hn : 0 < a := by linarith [(abs_le.mp ha).1]
  have he := point_identity hm hp i i true false
  rw [entry hp,if_pos rfl] at he
  change a * _ = _ at he
  norm_num [sign] at he
  have h : a * (1 + ⟪point T ι i true,point T ι i false⟫) ≤ 14*c := by
    linarith only [(abs_le.mp ha).2,he,(abs_le.mp (signed_bound T (ι i) (ι i) true false)).2]
  refine ((le_div_iff₀' hn).mpr h).trans ?_
  rw [div_le_div_iff₀ hn (by linarith : (0:ℝ) < m)]
  nlinarith only [mul_le_mul_of_nonneg_right
    (show (m:ℝ) ≤ 2*a by linarith [(abs_le.mp ha).1]) hc]

/-- Off the diagonal the error is `O(1/m²)` per entry. The diagonal
only needs an `O(1/m)` bound. -/
theorem point_error (i j : Fin m) (a b : Bool) :
    |m * (⟪point T ι i a,point T ι j b⟫ - if i=j then sign a * sign b else 0) -
        signed T (ι i) (ι j) a b| ≤ 98*c^2/m + if i=j then 7*c else 0 := by
  let z := ⟪point T ι i a,point T ι j b⟫
  let w := ‖T.x (ι i) a‖ * ‖T.x (ι j) b‖
  have hw : |w-m| ≤ 7*c := product_bound hp i j a b
  have hid : w*z = signed T (ι i) (ι j) a b +
      if i=j then sign a * sign b * m else 0 :=
    (point_identity hm hp i j a b).trans (entry hp i j a b)
  have he : m * (z - if i=j then sign a * sign b else 0) - signed T (ι i) (ι j) a b =
      (m-w)*z := by split_ifs at * <;> linarith only [hid]
  rw [he, abs_mul, abs_sub_comm]
  refine (mul_le_mul_of_nonneg_right hw (abs_nonneg z)).trans ?_
  by_cases hij : i = j
  · have h1 : |z| ≤ 1 := by
      have hn (k : Fin m) (t : Bool) : ‖point T ι k t‖ = 1 := by
        have he := point_self hc hm hp k t
        rw [real_inner_self_eq_norm_sq] at he
        nlinarith [norm_nonneg (point T ι k t)]
      exact (abs_real_inner_le_norm _ _).trans (by rw [hn,hn,one_mul])
    rw [if_pos hij]
    exact (mul_le_of_le_one_right (by positivity) h1).trans (le_add_of_nonneg_left (by positivity))
  rw [if_neg hij,add_zero] at hid ⊢
  have h2 : w * |z| ≤ 7*c := by
    rw [← abs_of_nonneg (show 0 ≤ w by unfold w; positivity),← abs_mul,hid]
    exact signed_bound _ _ _ _ _
  rw [le_div_iff₀ (by linarith : (0:ℝ) < m)]
  have h3 : (m:ℝ) * |z| ≤ 14*c := by
    linarith only [h2,mul_le_mul_of_nonneg_right
      (show (m:ℝ) ≤ 2*w by linarith [(abs_le.mp hw).1]) (abs_nonneg z)]
  linarith only [mul_le_mul_of_nonneg_right h3 hc]

end SC.Repeat
