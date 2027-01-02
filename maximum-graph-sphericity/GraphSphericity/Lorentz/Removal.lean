import GraphSphericity.Lorentz.Positive

/-! # Removing the positive block

The orthogonal component is computed by the Gram solve. Its loss of
square is bounded by the square of the sum of the removed coefficients
when those coefficients are nonnegative.
-/

noncomputable section
namespace GS.Lorentz.Ordered
open Finset

variable {p q D : ℕ} (P : Ordered p q D)

def coeff (x : V D) : Fin p → ℝ := P.solve fun j => B x (P.b j)
def proj (x : V D) := L P.b (P.coeff x)
def remove (x : V D) := x - P.proj x

lemma remove_orth (x : V D) (j : Fin p) : B (P.remove x) (P.b j) = 0 := by
  rw [remove,B_sub,proj,coeff,P.solve_eq,sub_self]

lemma remove_left (x y : V D) (hy : ∀ j, B y (P.b j) = 0) : B (P.remove x) y = B x y := by
  rw [remove,B_sub,B_comm (P.proj x),proj,B_L']
  simp [hy]

lemma remove_dot (x y : V D) :
    B (P.remove x) (P.remove y) = B x y - B (P.proj x) (P.proj y) := by
  have he : B (P.remove x) (P.proj y) = 0 := by
    simp [proj,B_L',P.remove_orth]
  rw [remove,B_sub,sub_eq_zero] at he
  rw [P.remove_left x _ (P.remove_orth y),remove,B_sub',he]

lemma coeff_nn (i : Fin q) (j : Fin p) : 0 ≤ P.coeff (P.a i) j :=
  P.solve_nn (fun k => (P.across i k).le) j

lemma projected_nonneg (i j : Fin q) : 0 ≤ B (P.proj (P.a i)) (P.proj (P.a j)) := by
  rw [proj,B_L]
  refine sum_nonneg fun k _ => mul_nonneg (P.coeff_nn i k) ?_
  rw [B_comm,proj,coeff,P.solve_eq]
  exact (P.across j k).le

def u (i : Fin q) := P.remove (P.a i)
def Z := P.remove P.X
def θ (i : Fin q) := ∑ j, P.coeff (P.a i) j

lemma off_u : Off P.u := by
  intro i j hij
  rw [u,u,P.remove_dot]
  exact lt_of_le_of_lt (sub_le_self _ (P.projected_nonneg i j)) (P.same_a i j hij)

lemma Z_neg : B P.Z P.Z < 0 := by
  rw [Z,P.remove_dot]
  exact lt_of_le_of_lt (sub_le_self _ (P.nonneg _)) P.witness.neg

lemma Z_u (i : Fin q) : B P.Z (P.u i) < 0 := by
  have ho : ∀ j, B (P.u i) (P.b j) = 0 := P.remove_orth _
  rw [Z,P.remove_left _ _ ho]
  apply P.negative_on (i := i)
  · intro j
    rw [B_comm]
    exact P.remove_orth _ _
  intro k hk
  rw [← P.remove_left _ _ ho]
  exact P.off_u k i hk

lemma θ_nn (i : Fin q) : 0 ≤ P.θ i := sum_nonneg fun j _ => P.coeff_nn i j

lemma u_time (i : Fin q) : T (P.u i) = 1 - P.θ i := by
  rw [u,remove,T_sub,P.ta,proj,P.time_comb]
  rfl

lemma u_square (i : Fin q) : 1 - P.θ i ^ 2 ≤ B (P.u i) (P.u i) := by
  rw [u,P.remove_dot,P.aa,sub_le_sub_iff_left,proj,expand,θ,sq,sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun k _ => mul_le_of_le_one_right
    (mul_nonneg (P.coeff_nn i j) (P.coeff_nn i k)) ?_
  by_cases h : j = k
  · exact le_of_eq (by rw [h,P.bb])
  exact (P.same_b j k h).le.trans zero_le_one

end GS.Lorentz.Ordered
