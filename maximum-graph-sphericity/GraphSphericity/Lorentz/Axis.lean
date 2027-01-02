import GraphSphericity.Lorentz.Removal

/-! # A unit time axis in the orthogonal complement -/

noncomputable section
namespace GS.Lorentz.Ordered
open Finset

variable {p q D : ℕ} (P : Ordered p q D)

/-- Add the projection correction to the null vector representing -T. -/
def g := light D + L P.b (P.solve 1)
def gamma := Real.sqrt (T P.g)
def axis := P.gamma⁻¹ • P.g

lemma g_orth (j : Fin p) : B P.g (P.b j) = 0 := by
  rw [g,B_add,B_light,P.tb,P.solve_eq,Pi.one_apply,neg_add_cancel]

lemma g_dot (x : V D) (hx : ∀ j, B x (P.b j) = 0) : B P.g x = -T x := by
  rw [g,B_add,B_light,B_comm (L _ _),B_L']
  simp [hx]

lemma g_lower : (p:ℝ) ≤ T P.g := by
  rw [g,T_add,T_light,zero_add,P.time_comb]
  calc
    (p:ℝ) = ∑ _ : Fin p, (1:ℝ) := by simp
    _ ≤ _ := sum_le_sum fun j _ => P.solve_ge (r := 1) (fun _ => zero_le_one) j

lemma gamma_sq : P.gamma ^ 2 = T P.g :=
  Real.sq_sqrt ((Nat.cast_nonneg p).trans P.g_lower)

lemma gamma_pos (hp : 0 < p) : 0 < P.gamma :=
  Real.sqrt_pos.mpr ((Nat.cast_pos.mpr hp).trans_le P.g_lower)

lemma axis_orth (j : Fin p) : B P.axis (P.b j) = 0 := by
  rw [axis,B_smul,P.g_orth,mul_zero]

lemma axis_time (hp : 0 < p) : T P.axis = P.gamma := by
  rw [axis,T_smul,← P.gamma_sq,sq,inv_mul_cancel_left₀ (P.gamma_pos hp).ne']

lemma axis_square (hp : 0 < p) : B P.axis P.axis = -1 := by
  have h := P.gamma_pos hp
  rw [axis,B_smul,B_smul',P.g_dot P.g P.g_orth,← P.gamma_sq]
  field_simp

def t (x : V D) := -B P.axis x

lemma t_Z (hp : 0 < p) : 0 < P.t P.Z := by
  rw [t,B_comm,Z,P.remove_left _ _ P.axis_orth]
  exact neg_pos.mpr (future_negative P.witness.neg P.future
    (by rw [P.axis_square hp]; norm_num) ((P.gamma_pos hp).trans_eq (P.axis_time hp).symm))

lemma t_u (i : Fin q) : P.t (P.u i) = (1-P.θ i)/P.gamma := by
  rw [t,axis,B_smul,P.g_dot (P.u i) (P.remove_orth _),P.u_time,mul_neg,
    neg_neg,div_eq_mul_inv,mul_comm]

/-- Only positive time coordinates require a lower bound on the square. -/
lemma lower (hp : 0 < p) (i : Fin q) (hi : 0 < P.t (P.u i)) :
    (p:ℝ) * P.t (P.u i)^2 ≤ B (P.u i) (P.u i) := by
  have hg := P.gamma_pos hp
  have he : P.gamma * P.t (P.u i) = 1-P.θ i := by
    rw [P.t_u,mul_div_cancel₀ _ hg.ne']
  have ht : 0 < 1-P.θ i := he ▸ mul_pos hg hi
  calc
    _ ≤ P.gamma^2 * P.t (P.u i)^2 := by
      rw [P.gamma_sq]
      exact mul_le_mul_of_nonneg_right P.g_lower (sq_nonneg _)
    _ = (1-P.θ i)^2 := by rw [← mul_pow,he]
    _ ≤ 1 - P.θ i^2 := by nlinarith only [mul_nonneg (P.θ_nn i) ht.le]
    _ ≤ _ := P.u_square i

end GS.Lorentz.Ordered
