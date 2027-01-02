import GraphSphericity.Lorentz.Axis
import GraphSphericity.Core.Space
import GraphSphericity.Time.Normalized

/-!
# Spatial coordinates and normalization

Realize the spatial components of all the projected vertices and the
timelike witness together. This keeps the same dimension for the
feasible point of the time-axis lemma.
-/

noncomputable section
namespace GS.Lorentz.Ordered
open EndStatement
open scoped RealInnerProductSpace

variable {p q D : ℕ} (P : Ordered p q D)

def spatial (x : V D) := x - P.t x • P.axis

lemma spatial_orth (x : V D) (hx : ∀ j, B x (P.b j) = 0) (j : Fin p) :
    B (P.spatial x) (P.b j) = 0 := by
  rw [spatial,B_sub,B_smul,hx,P.axis_orth,mul_zero,sub_zero]

lemma spatial_axis (hp : 0 < p) (x : V D) : B (P.spatial x) P.axis = 0 := by
  rw [spatial,B_sub,B_smul,P.axis_square hp,t,B_comm x]
  ring

lemma spatial_dot (hp : 0 < p) (x y : V D) :
    B (P.spatial x) (P.spatial y) = B x y + P.t x * P.t y := by
  simp only [spatial,B_sub,B_sub',B_smul,B_smul',P.axis_square hp,t,B_comm x P.axis]
  ring

include P in
theorem normalized (hp : 0 < p) (hq : 0 < q) : Projection p q D := by
  let r : Option (Fin q) → V D
    | none => P.Z
    | some i => P.u i
  have hr (i : Option (Fin q)) (j : Fin p) : B (r i) (P.b j) = 0 := by
    cases i <;> exact P.remove_orth _ j
  obtain ⟨y,hy⟩ := Core.spatial P.b P.axis P.onto (by rw [P.axis_square hp]; norm_num)
    P.axis_orth (fun i => P.spatial (r i)) (fun i => P.spatial_orth _ (hr i))
    (fun i => P.spatial_axis hp _)
  have hxy (i j) : ⟪y i,y j⟫ = B (r i) (r j) + P.t (r i) * P.t (r j) := by
    rw [hy,P.spatial_dot hp]
  have hz := P.t_Z hp
  have hn : ‖y none‖ < P.t P.Z := by
    have he : ‖y none‖^2 = B P.Z P.Z + P.t P.Z * P.t P.Z := by
      rw [← real_inner_self_eq_norm_sq,hxy]
    nlinarith only [he,hz,P.Z_neg]
  refine Time.normalized (p := p) (fun i => y (some i)) (fun i => P.t (P.u i))
    ?_ ((P.t P.Z)⁻¹ • y none) ?_ ?_ (P.many hq) ?_
  · intro i j hij
    rw [hxy]
    exact add_lt_of_neg_left _ (P.off_u i j hij)
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hz),inv_mul_lt_iff₀ hz,mul_one]
    exact hn
  · intro i
    rw [real_inner_smul_left,hxy,inv_mul_le_iff₀ hz]
    exact add_le_of_nonpos_left (P.Z_u i).le
  · intro i hi
    rw [← real_inner_self_eq_norm_sq,hxy]
    change _ ≤ B (P.u i) (P.u i) + P.t (P.u i) * P.t (P.u i) - P.t (P.u i)^2
    rw [← sq,add_sub_cancel_right]
    exact P.lower hp i hi

end GS.Lorentz.Ordered
