import SphericalCodes.Fixed.Setup

/-!
# Weighted sums on the finite table

The table weights have sum at most one. We use the same notation for
all moments, and keep the missing mass in the inequalities.
-/

noncomputable section
open scoped RealInnerProductSpace Classical
open Finset
namespace SC.Fixed.Table

variable {h : ℕ} {c : ℝ} (T : Table h c)

def E (f : T.I → ℝ) := ∑ i, T.p i * f i

def E2 (f : T.I → T.I → ℝ) := T.E fun i => T.E (f i)

def vec (X : T.I → T.V) (f : T.I → ℝ) := ∑ i, (T.p i * f i) • X i

lemma mono {f g : T.I → ℝ} (h : ∀ i, f i ≤ g i) : T.E f ≤ T.E g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (T.pos i).le

lemma mono₂ {f g : T.I → T.I → ℝ} (h : ∀ i j, f i j ≤ g i j) : T.E2 f ≤ T.E2 g :=
  T.mono fun i => T.mono (h i)

lemma nonneg {f : T.I → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ T.E f :=
  sum_nonneg fun i _ => mul_nonneg (T.pos i).le (h i)

lemma nonneg₂ {f : T.I → T.I → ℝ} (h : ∀ i j, 0 ≤ f i j) : 0 ≤ T.E2 f :=
  T.nonneg fun i => T.nonneg (h i)

lemma const (b : ℝ) : T.E (fun _ => b) = (∑ i, T.p i) * b := (sum_mul ..).symm

lemma const_le {b : ℝ} (hb : 0 ≤ b) : T.E (fun _ => b) ≤ b := by
  rw [T.const]
  exact mul_le_of_le_one_left hb T.mass

lemma le_const {f : T.I → ℝ} {b : ℝ} (hb : 0 ≤ b) (hf : ∀ i, f i ≤ b) : T.E f ≤ b :=
  (T.mono hf).trans (T.const_le hb)

lemma le_const₂ {f : T.I → T.I → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ i j, f i j ≤ b) : T.E2 f ≤ b :=
  T.le_const hb fun i => T.le_const hb (hf i)

lemma abs_E (f : T.I → ℝ) : |T.E f| ≤ T.E (fun i => |f i|) := by
  unfold E
  refine (abs_sum_le_sum_abs ..).trans ?_
  exact sum_le_sum fun i _ => by rw [abs_mul, abs_of_pos (T.pos i)]

lemma abs_E2 (f : T.I → T.I → ℝ) : |T.E2 f| ≤ T.E2 (fun i j => |f i j|) :=
  (T.abs_E _).trans (T.mono fun i => T.abs_E (f i))

lemma add (f g : T.I → ℝ) : T.E (fun i => f i + g i) = T.E f + T.E g := by
  simp [E, mul_add, sum_add_distrib]

lemma sub (f g : T.I → ℝ) : T.E (fun i => f i - g i) = T.E f - T.E g := by
  simp [E, mul_sub, sum_sub_distrib]

lemma scale (b : ℝ) (f : T.I → ℝ) : T.E (fun i => b * f i) = b * T.E f := by
  simp [E, mul_sum, mul_left_comm b]

lemma scale' (f : T.I → ℝ) (b : ℝ) : T.E (fun i => f i * b) = T.E f * b := by
  simp [E, sum_mul, mul_assoc]

lemma add₂ (f g : T.I → T.I → ℝ) :
    T.E2 (fun i j => f i j + g i j) = T.E2 f + T.E2 g := by simp [E2, T.add]

lemma sub₂ (f g : T.I → T.I → ℝ) :
    T.E2 (fun i j => f i j - g i j) = T.E2 f - T.E2 g := by simp [E2, T.sub]

lemma scale₂ (b : ℝ) (f : T.I → T.I → ℝ) :
    T.E2 (fun i j => b * f i j) = b * T.E2 f := by simp [E2, T.scale]

lemma E_sum {ι : Type} [Fintype ι] (f : ι → T.I → ℝ) :
    T.E (fun i => ∑ a, f a i) = ∑ a, T.E (f a) := by
  simp only [E, mul_sum]
  rw [sum_comm]

lemma E2_sum {ι : Type} [Fintype ι] (f : ι → T.I → T.I → ℝ) :
    T.E2 (fun i j => ∑ a, f a i j) = ∑ a, T.E2 (f a) := by
  simp only [E2, T.E_sum]

lemma swap (f : T.I → T.I → ℝ) : T.E2 (fun i j => f j i) = T.E2 f := by
  simp only [E2, E, mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

lemma commute (f : T.I → T.I → ℝ) :
    T.E (fun i => T.E fun j => f i j) = T.E (fun j => T.E fun i => f i j) :=
  (T.swap f).symm

lemma product (f g : T.I → ℝ) :
    T.E2 (fun i j => f i * g j) = T.E f * T.E g := by
  simp only [E2, T.scale, T.scale']

lemma left_inner_vec (x : T.V) (X : T.I → T.V) (f : T.I → ℝ) :
    ⟪x, T.vec X f⟫ = T.E (fun i => ⟪x,X i⟫ * f i) := by
  simp only [vec, inner_sum, real_inner_smul_right, E]
  refine sum_congr rfl fun i _ => ?_
  ring

lemma right_inner_vec (X : T.I → T.V) (f : T.I → ℝ) (x : T.V) :
    ⟪T.vec X f, x⟫ = T.E (fun i => f i * ⟪X i,x⟫) := by
  simp only [vec, sum_inner, real_inner_smul_left, E, mul_assoc]

lemma vec_inner (X Y : T.I → T.V) (f g : T.I → ℝ) :
    ⟪T.vec X f, T.vec Y g⟫ = T.E2 (fun i j => ⟪X i,Y j⟫ * (f i * g j)) := by
  rw [T.right_inner_vec]
  simp only [T.left_inner_vec, E2, ← T.scale, mul_left_comm]

lemma gram_positive (X : T.I → T.V) (f : T.I → ℝ) :
    0 ≤ T.E2 (fun i j => ⟪X i,X j⟫ * (f i * f j)) := by
  rw [← T.vec_inner]
  exact real_inner_self_nonneg

lemma cauchy (f g : T.I → ℝ) :
    T.E (fun i => f i * g i) ^ 2 ≤ T.E (fun i => f i ^ 2) * T.E (fun i => g i ^ 2) := by
  have hs := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (T.p i) * f i)
    (fun i => Real.sqrt (T.p i) * g i)
  simp_rw [mul_mul_mul_comm (Real.sqrt _) _ (Real.sqrt _), ← sq, mul_pow,
    Real.sq_sqrt (T.pos _).le] at hs
  exact hs

lemma cauchy₂ (f g : T.I → T.I → ℝ) :
    T.E2 (fun i j => f i j * g i j) ^ 2 ≤
      T.E2 (fun i j => f i j ^ 2) * T.E2 (fun i j => g i j ^ 2) := by
  let a (i : T.I) := Real.sqrt (T.E fun j => f i j ^ 2)
  let b (i : T.I) := Real.sqrt (T.E fun j => g i j ^ 2)
  have ha (i : T.I) : a i ^ 2 = T.E fun j => f i j ^ 2 :=
    Real.sq_sqrt (T.nonneg fun _ => sq_nonneg _)
  have hb (i : T.I) : b i ^ 2 = T.E fun j => g i j ^ 2 :=
    Real.sq_sqrt (T.nonneg fun _ => sq_nonneg _)
  have hp (i : T.I) : |T.E (fun j => f i j * g i j)| ≤ a i * b i := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [sq_abs, mul_pow, ha, hb]
    exact T.cauchy _ _
  have hs := T.cauchy a b
  simp_rw [ha,hb] at hs
  exact (sq_le_sq.mpr ((T.abs_E _).trans ((T.mono hp).trans (le_abs_self _)))).trans hs

lemma sq_E (f : T.I → ℝ) : (T.E f)^2 ≤ T.E (fun i => f i ^ 2) := by
  have hs := T.cauchy f (fun _ => 1)
  simp only [mul_one, one_pow] at hs
  exact hs.trans (mul_le_of_le_one_right (T.nonneg fun _ => sq_nonneg _)
    (T.const_le zero_le_one))

lemma sq_E2 (f : T.I → T.I → ℝ) : (T.E2 f)^2 ≤ T.E2 (fun i j => f i j ^ 2) :=
  (T.sq_E _).trans (T.mono fun _ => T.sq_E _)

end SC.Fixed.Table
