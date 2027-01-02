import EndStatement
import GraphSphericity.Time.Move

/-!
# Normalizing the projected vectors

An explicit change of time axis preserves every Lorentz product.
The spatial coordinates after the change can be normalized in the
original Euclidean space.
-/

noncomputable section
namespace GS.Time
open EndStatement
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Spatial part of the change of axis. -/
def spatial (s : ℝ) (v x : E) (t u : ℝ) := x - ((t+u)/(1+s)) • v

lemma spatial_inner {s t u r w : ℝ} {v x z : E}
    (hs : 0 < s) (hv : s^2 = 1-‖v‖^2)
    (hx : u = (t - ⟪v,x⟫) / s) (hz : w = (r - ⟪v,z⟫) / s) :
    ⟪spatial s v x t u,spatial s v z r w⟫ - u*w = ⟪x,z⟫ - t*r := by
  have h₁ : ⟪x,v⟫ = t - u*s := by rw [real_inner_comm]; linarith [(eq_div_iff hs.ne').mp hx]
  have h₂ : ⟪v,z⟫ = r - w*s := by linarith [(eq_div_iff hs.ne').mp hz]
  have h₃ : ‖v‖^2 = 1-s^2 := by linarith
  simp only [spatial, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, h₁, h₂, h₃]
  field_simp
  ring

private lemma spatial_ne {P a b : ℝ} (hp : 0 < P) {x z : E}
    (hx : P * a^2 ≤ ‖x‖^2) (h : ⟪x,z⟫ < a*b) : x ≠ 0 := by
  rintro rfl
  rw [norm_zero,zero_pow (by decide : 2 ≠ 0)] at hx
  have hz : a = 0 := by nlinarith [nonpos_of_mul_nonpos_right hx hp]
  simp [hz] at h

private lemma unit_bound {P a b : ℝ} (hp : 0 < P)
    {x z : E} (hx : P * a^2 ≤ ‖x‖^2) (hz : P * b^2 ≤ ‖z‖^2)
    (h : ⟪x,z⟫ < a*b) :
    ⟪‖x‖⁻¹ • x, ‖z‖⁻¹ • z⟫ < 1 / P := by
  have hxn := norm_pos_iff.mpr (spatial_ne hp hx h)
  have hzn := norm_pos_iff.mpr (spatial_ne (z := x) (b := a) hp hz
    (by rw [real_inner_comm,mul_comm b]; exact h))
  have hbnd : a*b*P ≤ ‖x‖*‖z‖ := by
    have hs : (a*b*P)^2 ≤ (‖x‖*‖z‖)^2 := by
      rw [mul_pow ‖x‖, show (a*b*P)^2 = P*a^2*(P*b^2) by ring]
      exact mul_le_mul hx hz (by positivity) (sq_nonneg _)
    exact le_of_sq_le_sq hs (by positivity)
  rw [real_inner_smul_left,real_inner_smul_right]
  field_simp
  linarith only [mul_lt_mul_of_pos_right h hp,hbnd]

/-- The normal-sphere bound, after projection to a timelike complement. -/
theorem normalized {d p q : ℕ} (y : Fin q → Space d) (t : Fin q → ℝ)
    (h : ∀ i j, i ≠ j → ⟪y i,y j⟫ < t i * t j)
    (w : Space d) (hw : ‖w‖ < 1) (hf : ∀ i, ⟪w,y i⟫ ≤ t i) (hq : 2 ≤ q)
    (hb : ∀ i, 0 < t i → (p:ℝ)*t i^2 ≤ ‖y i‖^2 - t i^2) :
    ∃ x : Fin q → Space d, (∀ i, ⟪x i,x i⟫ = 1) ∧
      ∀ i j, i ≠ j → ⟪x i,x j⟫ < 1/((p:ℝ)+1) := by
  obtain ⟨v,hv,hm⟩ := move y t h w hw hf
  let s := Real.sqrt (1-‖v‖^2)
  let u (i) := (t i - ⟪v,y i⟫) / s
  let z (i) := spatial s v (y i) (t i) (u i)
  have hv' : 0 < 1-‖v‖^2 := by nlinarith [norm_nonneg v]
  have hs : 0 < s := Real.sqrt_pos.mpr hv'
  have htr (i j) : ⟪z i,z j⟫ - u i*u j = ⟪y i,y j⟫ - t i*t j :=
    spatial_inner hs (Real.sq_sqrt hv'.le) rfl rfl
  have hsg (i j) (hij : i ≠ j) : ⟪z i,z j⟫ < u i*u j := by
    linarith only [htr i j,h i j hij]
  have hn (i) : 0 ≤ u i := (hm i).1
  have hsq (i) : ((p:ℝ)+1) * u i^2 ≤ ‖z i‖^2 := by
    rcases (hn i).eq_or_lt with he | he
    · rw [← he]
      simp
    have hu : u i ≤ max 0 (t i) := (hm i).2
    have ht := (lt_max_iff.mp (he.trans_le hu)).resolve_left (lt_irrefl _)
    rw [max_eq_right ht.le] at hu
    have hz := htr i i
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hz
    linarith only [hz,hb i ht,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hn i) hu 2) (Nat.cast_nonneg (α := ℝ) p)]
  have hpos : 0 < (p:ℝ)+1 := by positivity
  refine ⟨fun i => ‖z i‖⁻¹ • z i,fun i => ?_,fun i j hij =>
    unit_bound hpos (hsq i) (hsq j) (hsg i j hij)⟩
  have hne : z i ≠ 0 := by
    let : Nontrivial (Fin q) := Fin.nontrivial_iff_two_le.mpr hq
    obtain ⟨j,hj⟩ := exists_ne i
    exact spatial_ne hpos (hsq i) (hsg i j hj.symm)
  rw [real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne),one_pow]

end GS.Time
