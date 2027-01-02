import SphericalCodes.Fixed.Covariance

/-!
# Transferring the mixed symmetry to the Gram matrices

Use the near identity PᵢⱼAᵢⱼ = √h Aⱼᵢ twice, then the covariance
bound, to compare h B with the entrywise product P L. Testing
against B gives a strict contraction when h is greater than one.
-/

noncomputable section
open scoped RealInnerProductSpace Classical
open Finset
namespace SC.Fixed.Table.Frame
open Error

variable {h : ℕ} {c : ℝ} {T : Table h c} (F : T.Frame h)

private def N (i j : T.I) :=
  T.E (fun k => (F.P k i * T.A k i) * (F.P k j * T.A k j))

private def residual (i j : T.I) := F.N i j - F.P i j * T.L i j

private def change (i j : T.I) :=
  T.E (fun k => (F.P k i * F.P k j - F.P i j) * (T.A k i * T.A k j))

private def moment (i j : T.I) (a b : Fin h) :=
  T.E (fun k => F.Z a b k * (T.A k i * T.A k j))

private def normMoment (i j : T.I) := ∑ a, ∑ b, F.moment i j a b ^ 2

private lemma product_center (i j k : T.I) :
    F.P k i * F.P k j - F.P i j =
      ∑ a, ∑ b, (F.z a i * F.z b j) * F.Z a b k := by
  simp only [Z, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, Fintype.sum_ite_eq]
  rw [P,P,P,sum_mul_sum]
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

private lemma residual_eq (i j : T.I) :
    F.residual i j = ∑ a, ∑ b, (F.z a i * F.z b j) * F.moment i j a b := by
  have he : F.residual i j = F.change i j := by
    unfold residual N L change
    rw [← T.scale, ← T.sub]
    refine congrArg T.E (funext fun k => ?_)
    ring
  rw [he]
  simp only [change,F.product_center,sum_mul,T.E_sum,mul_assoc,moment,T.scale]

private lemma residual_sq (hf : F.Null) (hc : 0 ≤ c) (i j : T.I) :
    F.residual i j ^ 2 ≤ M c ^ 2 * F.normMoment i j := by
  let f (p : Fin h × Fin h) := F.z p.1 i * F.z p.2 j
  let g (p : Fin h × Fin h) := F.moment i j p.1 p.2
  have hf2 : (∑ p, f p ^ 2) = F.l i * F.l j := by
    rw [Fintype.sum_prod_type,l,l,P,P,sum_mul_sum]
    simp only [f,mul_pow,← sq]
  have hg : 0 ≤ F.normMoment i j :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hs := sum_mul_sq_le_sq_mul_sq univ f g
  rw [hf2,Fintype.sum_prod_type,Fintype.sum_prod_type] at hs
  rw [F.residual_eq]
  have hu := mul_le_mul (F.l_le hf hc i) (F.l_le hf hc j) (F.l_nonneg _) (sq_nonneg _)
  rw [← sq] at hu
  exact hs.trans (mul_le_mul_of_nonneg_right hu hg)

private lemma moment_eq :
    T.E2 F.normMoment = T.E2 (fun i j => F.R i j * T.B i j ^ 2) := by
  rw [← T.gram_swap]
  refine congrArg T.E2 (funext fun i => funext fun j => ?_)
  unfold normMoment
  simp_rw [F.R_eq,sum_mul,T.E2_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [moment,sq,← T.product]
  refine congrArg T.E2 (funext fun k => funext fun l => ?_)
  ring

private lemma transfer_bound (hf : F.Null) (hh : 0 < h) (hc : 0 ≤ c) :
    T.E2 (fun i j => T.B i j * F.N i j) -
      T.E2 (fun i j => T.B i j * (F.P i j * T.L i j)) ≤ transfer h c := by
  have hM : 0 ≤ M c := sq_nonneg _
  have h₁ : T.E2 (fun i j => |F.residual i j|) ≤ M c * Real.sqrt (cov h c) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    refine (T.sq_E2 _).trans ?_
    simp only [sq_abs]
    refine (T.mono₂ (F.residual_sq hf hc)).trans ?_
    rw [T.scale₂,F.moment_eq]
    have hn : 0 ≤ T.E2 F.normMoment := T.nonneg₂ fun i j =>
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    rw [F.moment_eq] at hn
    rw [Real.sq_sqrt (hn.trans (F.covariance hf hh hc))]
    exact mul_le_mul_of_nonneg_left (F.covariance hf hh hc) (sq_nonneg _)
  rw [← T.sub₂]
  have hp (i j : T.I) : T.B i j * F.N i j - T.B i j * (F.P i j * T.L i j) ≤
      M c * |F.residual i j| := by
    rw [← mul_sub]
    exact (le_abs_self _).trans ((abs_mul ..).le.trans
      (mul_le_mul_of_nonneg_right (T.B_abs i j) (abs_nonneg _)))
  refine (T.mono₂ hp).trans ?_
  rw [T.scale₂, transfer,sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left h₁ hM

private lemma replacement (hf : F.Null) (hc : 0 ≤ c) :
    h * T.S - T.E2 (fun i j => T.B i j * F.N i j) ≤ Error.replace h c := by
  let r := Real.sqrt h
  let x k i := F.P k i * T.A k i
  let y k i := r * T.A i k
  let d k i := |x k i - y k i|
  let d' i := T.E (fun k => d k i)
  have hd : T.E d' ≤ mix h c := (T.swap d).le.trans (F.mixed_bound hf hc)
  have hM : 0 ≤ M c := sq_nonneg _
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hs (i j k : T.I) :
      |y k i * y k j - x k i * x k j| ≤
        (2*c)*(M c + r)*d k i + (2*c)*(M c + r)*d k j := by
    have hx : |x k i| ≤ (2*c)*(M c+r) := by
      unfold x
      rw [abs_mul, mul_comm]
      exact mul_le_mul (T.A_abs k i) ((F.P_abs hf hc _ _).trans (le_add_of_nonneg_right hr))
        (abs_nonneg _) (by positivity)
    have hy : |y k j| ≤ (2*c)*(M c+r) := by
      unfold y
      rw [abs_mul, mul_comm, abs_of_nonneg hr]
      exact mul_le_mul (T.A_abs j k) (le_add_of_nonneg_left hM) hr (by positivity)
    rw [show y k i * y k j - x k i * x k j =
      y k j * (y k i - x k i) + x k i * (y k j - x k j) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (y k j) _,abs_mul (x k i) _,abs_sub_comm (y k i),abs_sub_comm (y k j)]
    exact add_le_add (mul_le_mul_of_nonneg_right hy (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
  have hb (i j : T.I) : (h:ℝ) * T.B i j = T.E (fun k => y k i * y k j) := by
    simp only [y,r,B,mul_mul_mul_comm (Real.sqrt _) _ (Real.sqrt _),← sq,
      Real.sq_sqrt (Nat.cast_nonneg _),T.scale]
  let b := (2*c)*(M c + r)
  have hp (i j : T.I) : (h:ℝ) * T.B i j ^ 2 - T.B i j * F.N i j ≤
      M c * (b * d' i + b * d' j) := by
    rw [show (h:ℝ) * T.B i j ^ 2 = T.B i j * (h * T.B i j) by ring, ← mul_sub, hb]
    unfold N
    rw [← T.sub]
    refine (le_abs_self _).trans ((abs_mul ..).le.trans ?_)
    refine mul_le_mul (T.B_abs _ _) ((T.abs_E _).trans ?_) (abs_nonneg _) hM
    simpa only [T.add,T.scale] using! T.mono (hs i j)
  unfold S
  rw [← T.scale₂,← T.sub₂]
  refine (T.mono₂ hp).trans ?_
  have hbd : 0 ≤ b := by unfold b; positivity
  have hd' i : 0 ≤ b * d' i := mul_nonneg hbd (T.nonneg fun _ => abs_nonneg _)
  have hu : T.E2 (fun i _ => b * d' i) ≤ b * mix h c := by
    refine (T.mono (fun i => T.const_le (hd' i))).trans ?_
    rw [T.scale]
    exact mul_le_mul_of_nonneg_left hd hbd
  have hv := (T.swap (fun i _ => b * d' i)).le.trans hu
  rw [T.scale₂,T.add₂]
  refine (mul_le_mul_of_nonneg_left (add_le_add hu hv) hM).trans ?_
  unfold Error.replace b r
  exact le_of_eq (by ring)

theorem B_bound (hf : F.Null) (hh : 2 ≤ h) (hc : 0 ≤ c) : T.S ≤ boundB h c := by
  have hp : 0 < h := by omega
  let r := Real.sqrt h
  have ht (i j : T.I) : 2*r*(T.B i j * (F.P i j * T.L i j)) ≤
      T.B i j ^ 2 * (F.P i j ^ 2 - h) + h * T.B i j ^ 2 + h * T.L i j ^ 2 := by
    have hr : r^2 = (h:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    rw [← hr]
    linarith [sq_nonneg (T.B i j * F.P i j - r * T.L i j)]
  have hs := T.mono₂ ht
  rw [T.scale₂,T.add₂,T.add₂,T.scale₂,T.scale₂,T.norm_L] at hs
  have hu := F.transfer_bound hf hp hc
  have hv := F.replacement hf hc
  have hw := F.weighted_square hf hp hc
  rw [boundB,le_div_iff₀ (factor hh)]
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  unfold S at *
  unfold r at *
  linarith [mul_le_mul_of_nonneg_left hu hr, mul_le_mul_of_nonneg_left hv hr]

end SC.Fixed.Table.Frame
