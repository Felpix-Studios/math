import SphericalCodes.Fixed.Squares

/-!
# The centered tensor squares of the null coordinates

R is the Gram matrix of the tensors zᵢzᵢᵀ − I. The mixed row Gram B
varies slowly for small H. Consequently the pairing of R with B²
is small. In contrast R itself has norm at least one in rank at
least two.
-/

noncomputable section
open scoped RealInnerProductSpace Classical
open Finset
namespace SC.Fixed.Table.Frame
open Error

variable {h : ℕ} {c : ℝ} {T : Table h c} (F : T.Frame h)

def R (i j : T.I) := F.P i j ^ 2 - F.l i - F.l j + h

def Z (a b : Fin h) (i : T.I) :=
  F.z a i * F.z b i - if a = b then 1 else 0

lemma R_eq (i j : T.I) :
    F.R i j = ∑ a, ∑ b, F.Z a b i * F.Z a b j := by
  simp only [R, F.sq_expand, Z, sub_mul, mul_sub, sum_sub_distrib,
    ite_mul, mul_ite, mul_one, one_mul, zero_mul, mul_zero]
  simp [l, P, sum_sub_distrib]
  ring

lemma weighted_square (hf : F.Null) (hh : 0 < h) (hc : 0 ≤ c) :
    T.E2 (fun i j => T.B i j ^ 2 * (F.P i j ^ 2 - h)) ≤ square h c := by
  let y (i j : T.I) := F.P i j ^ 2 - h
  let g (i j : T.I) := T.B i i ^ 2 * y i j
  have hb : T.E2 g ≤ M c ^ 2 * (2 * Error.length h c) := by
    have hh' (i : T.I) : T.E (g i) ≤ M c ^ 2 * |T.E (y i)| := by
      unfold g
      rw [T.scale]
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((T.B_abs i i).trans (le_abs_self _)))
          (abs_nonneg _))
    refine (T.mono hh').trans ?_
    rw [T.scale]
    exact mul_le_mul_of_nonneg_left (F.mean_square_row hf hh hc) (sq_nonneg _)
  let D := 8 * M c * (1+2*c)
  have hd : 0 ≤ D := by unfold D M; positivity
  have hp (i j : T.I) : 2 * (T.B i j ^ 2 * y i j) ≤
      g i j + g j i + D * (T.H i j * |y i j|) := by
    have ht := (le_abs_self ((-(T.B i i ^ 2 + T.B j j ^ 2 - 2 * T.B i j ^ 2))*y i j))
    rw [abs_mul,abs_neg] at ht
    have hv : |T.B i i ^ 2 + T.B j j ^ 2 - 2 * T.B i j ^ 2| * |y i j| ≤
        D * T.H i j * |y i j| :=
      mul_le_mul_of_nonneg_right (T.B_diff hc i j) (abs_nonneg _)
    have hy : y j i = y i j := by unfold y; rw [F.symm j i]
    unfold g
    rw [hy]
    linarith
  have hsum := T.mono₂ hp
  rw [T.scale₂,T.add₂,T.add₂,T.swap g,T.scale₂] at hsum
  change T.E2 (fun i j => T.B i j ^ 2 * y i j) ≤ _
  have hu : D * T.E2 (fun i j => T.H i j * |y i j|) ≤ D * support h c :=
    mul_le_mul_of_nonneg_left (F.support_bound hf hc) hd
  unfold D at hu hsum
  unfold square
  linarith

lemma covariance (hf : F.Null) (hh : 0 < h) (hc : 0 ≤ c) :
    T.E2 (fun i j => F.R i j * T.B i j ^ 2) ≤ cov h c := by
  let w i := M c ^ 2 * |F.l i - h|
  have hw : T.E w ≤ M c ^ 2 * Error.length h c := by
    unfold w
    rw [T.scale]
    exact mul_le_mul_of_nonneg_left (F.length_bound hf hh hc) (sq_nonneg _)
  have hu : T.E2 (fun i _ => w i) ≤ T.E w :=
    T.mono fun i => T.const_le (mul_nonneg (sq_nonneg _) (abs_nonneg _))
  have hv : T.E2 (fun _ j => w j) ≤ T.E w :=
    (T.swap (fun i _ => w i)).le.trans hu
  have hp (i j : T.I) : F.R i j * T.B i j ^ 2 ≤
      T.B i j^2 * (F.P i j ^ 2 - h) + w i + w j := by
    have hs (t : T.I) : -(T.B i j ^ 2) * (F.l t - h) ≤ w t := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((T.B_abs i j).trans (le_abs_self _)))
        (abs_nonneg _)
    unfold R
    linarith [hs i,hs j]
  have hs := T.mono₂ hp
  rw [T.add₂,T.add₂] at hs
  unfold cov
  linarith [F.weighted_square hf hh hc]

lemma R_lower (hh : 2 ≤ h) : 1 ≤ T.E2 (fun i j => F.R i j ^ 2) := by
  let V (a b : Fin h) := T.E (fun i => F.Z a b i ^ 2)
  let W (a b d e : Fin h) := T.E (fun i => F.Z a b i * F.Z d e i) ^ 2
  have he : T.E2 (fun i j => F.R i j ^ 2) = ∑ a, ∑ b, ∑ d, ∑ e, W a b d e := by
    have hpt (i j : T.I) :
        F.R i j ^ 2 = ∑ a, ∑ b, ∑ d, ∑ e, (F.Z a b i * F.Z d e i) *
          (F.Z a b j * F.Z d e j) := by
      rw [F.R_eq, sq]
      simp only [sum_mul,mul_sum]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
        sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
      ring
    simp_rw [hpt,T.E2_sum,T.product,← sq]
    rfl
  have hdiag : (∑ a, ∑ b, V a b ^ 2) ≤ T.E2 (fun i j => F.R i j ^ 2) := by
    rw [he]
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    have hw : V a b ^ 2 = W a b a b := by simp [W,V,sq]
    rw [hw]
    exact (single_le_sum (f := W a b a) (fun _ _ => sq_nonneg _) (mem_univ b)).trans
      (single_le_sum (f := fun d => ∑ e, W a b d e) (fun _ _ => sum_nonneg
        fun _ _ => sq_nonneg _) (mem_univ a))
  let a : Fin h := ⟨0,by omega⟩
  let b : Fin h := ⟨1,by omega⟩
  have hab : a ≠ b := by simp [a,b]
  have hv : 2 ≤ V a a + V a b + V b a + V b b := by
    have hp (i : T.I) : 2 * F.z a i ^ 2 + 2 * F.z b i ^ 2 - 2 ≤
        F.Z a a i ^ 2 + F.Z a b i ^ 2 + F.Z b a i ^ 2 + F.Z b b i ^ 2 := by
      simp only [Z,hab,Ne.symm hab,ite_true,ite_false]
      nlinarith [sq_nonneg (F.z a i ^ 2 + F.z b i ^ 2 - 2)]
    have hl := T.mono hp
    simp only [T.add,T.sub,T.scale,F.norm_z] at hl
    unfold V
    linarith [T.const_le (by norm_num : (0:ℝ) ≤ 2)]
  have ht (f : Fin h → ℝ) (hf : ∀ i, 0 ≤ f i) :
      f a + f b ≤ ∑ i, f i := by
    simpa [hab] using (sum_le_univ_sum_of_nonneg (s := {a,b}) hf)
  refine le_trans ?_ hdiag
  have hu := ht (fun i => ∑ j, V i j ^ 2) (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
  have h₁ := ht (fun j => V a j ^ 2) (fun _ => sq_nonneg _)
  have h₂ := ht (fun j => V b j ^ 2) (fun _ => sq_nonneg _)
  linarith [sq_nonneg (V a a - 1/2), sq_nonneg (V a b - 1/2),
    sq_nonneg (V b a - 1/2), sq_nonneg (V b b - 1/2)]

end SC.Fixed.Table.Frame
