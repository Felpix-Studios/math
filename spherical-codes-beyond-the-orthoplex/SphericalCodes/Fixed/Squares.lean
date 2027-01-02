import SphericalCodes.Fixed.Length

/-!
# Weighted squares of the mixed entries

The matrices B and L are the row and column Grams of A. Their squared
norms agree. The frame bound for W compares that norm to the squared
norm of K. Nearby centers have nearby rows of A, which lets us replace
the squared projection kernel by h against the weight B².
-/

noncomputable section
open scoped RealInnerProductSpace Classical
open Finset
namespace SC.Fixed.Table
open Error

variable {h : ℕ} {c : ℝ} (T : Table h c)

def B (i j : T.I) := T.E (fun k => T.A i k * T.A j k)
def L (i j : T.I) := T.E (fun k => T.A k i * T.A k j)
def S := T.E2 (fun i j => T.B i j ^ 2)

lemma B_symm (i j : T.I) : T.B i j = T.B j i := by simp [B,mul_comm]

lemma S_nonneg : 0 ≤ T.S := T.nonneg₂ fun _ _ => sq_nonneg _

lemma A_abs (i j : T.I) : |T.A i j| ≤ 2*c := (T.A_le i j).trans (T.H_upper i j)

lemma B_abs (i j : T.I) : |T.B i j| ≤ M c := by
  refine (T.abs_E _).trans (T.le_const (sq_nonneg _) fun k => ?_)
  rw [abs_mul, M, sq]
  exact mul_le_mul (T.A_abs i k) (T.A_abs j k) (abs_nonneg _)
    ((abs_nonneg _).trans (T.A_abs i k))

lemma gram_swap (f : T.I → T.I → ℝ) :
    T.E2 (fun i j => T.E2 (fun k l => f k l * (T.A k i * T.A l i) *
      (T.A k j * T.A l j))) = T.E2 (fun k l => f k l * T.B k l ^ 2) := by
  have hs (g : T.I → T.I → T.I → T.I → ℝ) :
      T.E2 (fun i j => T.E2 (fun k l => g i j k l)) =
      T.E2 (fun k l => T.E2 (fun i j => g i j k l)) := by
    unfold E2
    conv_lhs =>
      arg 2; ext i
      rw [T.commute]
    rw [T.commute]
    refine congrArg T.E (funext fun k => ?_)
    conv_lhs =>
      arg 2; ext i
      rw [T.commute]
    rw [T.commute]
  rw [hs]
  refine congrArg T.E2 (funext fun k => funext fun l => ?_)
  rw [B, sq, ← T.product, ← T.scale₂]
  simp only [mul_assoc]

lemma norm_L : T.E2 (fun i j => T.L i j ^ 2) = T.S := by
  have hs := T.gram_swap (fun _ _ => 1)
  simp only [one_mul] at hs
  refine Eq.trans ?_ hs
  refine congrArg T.E2 (funext fun i => funext fun j => ?_)
  rw [L,sq,← T.product]
  refine congrArg T.E2 (funext fun k => funext fun l => ?_)
  ring

lemma K_bound (hc : 0 ≤ c) (hg : 0 < gap h c) :
    T.E2 (fun i j => T.K i j^2) * (gap h c)^2 ≤ T.S := by
  let w k := T.vec T.U (fun i => T.A i k)
  have he : (gap h c) * T.E2 (fun i j => T.K i j^2) ≤
      T.E2 (fun i j => T.K i j * T.B i j) := by
    let e := stdOrthonormalBasis ℝ T.V
    let f (l : Fin (Module.finrank ℝ T.V)) (i : T.I) := ⟪e l,T.U i⟫
    let x l := T.vec T.U (f l)
    have hp (k : T.I) : ‖w k‖^2 =
        T.E2 (fun i j => T.K i j * (T.A i k * T.A j k)) := by
      rw [← real_inner_self_eq_norm_sq]
      exact T.vec_inner _ _ _ _
    have hb (i : T.I) : T.E (fun j => T.K i j * T.B i j) =
        T.E (fun k => T.E (fun j => T.K i j * (T.A i k * T.A j k))) := by
      rw [T.commute (fun k j => T.K i j * (T.A i k * T.A j k))]
      simp only [T.scale, B]
    have hm : T.E2 (fun i j => T.K i j * T.B i j) = T.E (fun k => ‖w k‖^2) := by
      simp only [E2,hb,hp]
      rw [T.commute]
    have hr (l k) : ⟪e l,w k⟫ = ⟪x l,T.W k⟫ := by
      unfold w x
      rw [T.left_inner_vec,T.right_inner_vec]
      rfl
    have hnorm (k : T.I) : ‖w k‖^2 = ∑ l, ⟪x l,T.W k⟫^2 := by
      rw [← real_inner_self_eq_norm_sq, ← e.sum_inner_mul_inner]
      refine sum_congr rfl fun l _ => ?_
      rw [real_inner_comm (e l) (w k),hr,sq]
    have he (i j : T.I) : T.K i j ^ 2 = ∑ l, T.K i j * (f l i * f l j) := by
      rw [sq, ← mul_sum, ← show ⟪T.U i,T.U j⟫ = ∑ l, f l i * f l j by
        rw [← e.sum_inner_mul_inner]
        refine sum_congr rfl fun l _ => ?_
        rw [real_inner_comm (e l) (T.U i)]]
      rfl
    rw [hm]
    simp_rw [hnorm,he,T.E_sum,T.E2_sum,mul_sum]
    refine sum_le_sum fun l _ => ?_
    have h₁ := T.W_lower hc (x l)
    unfold x at h₁
    rw [← real_inner_self_eq_norm_sq,T.vec_inner] at h₁
    exact h₁
  have hs := T.cauchy₂ T.K T.B
  let k := T.E2 (fun i j => T.K i j ^ 2)
  have hk : 0 ≤ k := T.nonneg₂ fun _ _ => sq_nonneg _
  rcases hk.eq_or_lt with e|e
  · change k * _ ≤ _
    rw [← e, zero_mul]
    exact T.S_nonneg
  apply le_of_mul_le_mul_left _ e
  have hsq := pow_le_pow_left₀ (mul_nonneg hg.le hk) he 2
  change k * (k * _) ≤ _
  change _ ≤ k * T.S at hs
  linarith


lemma B_diff (hc : 0 ≤ c) (i j : T.I) :
    |T.B i i ^ 2 + T.B j j ^ 2 - 2 * T.B i j ^ 2| ≤
      8 * M c * (1+2*c) * T.H i j := by
  let x := T.B i i
  let y := T.B j j
  let z := T.B i j
  have hn : 0 ≤ x := T.nonneg fun _ => mul_self_nonneg _
  have hy : 0 ≤ y := T.nonneg fun _ => mul_self_nonneg _
  have hz : z^2 ≤ x*y := by
    simpa only [sq] using! T.cauchy (T.A i) (T.A j)
  have hx : x ≤ M c := (le_abs_self _).trans (T.B_abs i i)
  have hy' : y ≤ M c := (le_abs_self _).trans (T.B_abs j j)
  have hd : x+y-2*z ≤ (1+2*c) * (2*T.H i j) := by
    have hs := T.W_upper hc (T.U i - T.U j)
    have he (k : T.I) : ⟪T.U i - T.U j,T.W k⟫^2 =
        T.A i k * T.A i k + T.A j k * T.A j k - 2 * (T.A i k * T.A j k) := by
      rw [inner_sub_left,A,A]
      ring
    simp_rw [he,T.sub,T.add,T.scale] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left (T.U_diff i j) (by positivity))
  have h₁ : 0 ≤ x-z + (y-z) := by nlinarith [sq_nonneg (x-y)]
  have hM : 0 ≤ M c := sq_nonneg _
  have hu : z ≤ M c := (le_abs_self _).trans (T.B_abs i j)
  have h₃ : x^2 + y^2 - 2*z^2 ≤ 4 * M c * (x+y-2*z) := by
    linarith [mul_nonneg (show 0 ≤ 4*M c - (x+y+2*z) by linarith) h₁]
  change |x^2 + y^2 - 2*z^2| ≤ _
  rw [abs_of_nonneg (by nlinarith [sq_nonneg (x-y)] : 0 ≤ x^2 + y^2 - 2*z^2)]
  linarith [mul_le_mul_of_nonneg_left hd hM]

end SC.Fixed.Table
