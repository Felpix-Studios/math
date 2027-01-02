import SphericalCodes.Limit.Defs
import SphericalCodes.Kernel.Trace
import SphericalCodes.Rigidity.Theorems

/-! # Center trace at two extra points -/

noncomputable section
namespace SC.Gap
open EndStatement Kernel Limit Finset
open scoped RealInnerProductSpace

def base (d : ℕ) : ℝ := 1 / ((d:ℝ)+2)

def excess (Z : Sample 2) : ℝ := Z.s - base Z.d

lemma excess_nonneg (Z : Sample 2) (hd : 10^6 ≤ Z.d) : 0 ≤ excess Z :=
  sub_nonneg.mpr ((Rigidity.twoExtraLower Z.d hd).trans (rho_le (by omega) ⟨Z.x,Z.code⟩))

private lemma trace_unprojected (Z : Sample 2) (hb : Z.b = 0) :
    tr Z.K = ∑ i, ‖Z.p.U i‖^2 := by
  have hz : Z.Y.R = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    rw [Z.Y.dim,hb]
  rw [Sample.K,(tr_lift (Blocks.K_psd Z.Y)).2]
  apply sum_congr rfl
  intro i _
  change Matrix.gram ℝ (Blocks.center Z.Y) i i = _
  have hi : Blocks.center Z.Y i = Z.p.U i := by
    apply Submodule.starProjection_eq_self_iff.mpr
    simp [hz]
  rw [Matrix.gram_apply,hi,real_inner_self_eq_norm_sq]

/-- Both descriptions pair every label with its unique close partner.
Summing defects avoids having to choose an ordering or orientation. -/
lemma trace_matching (Z : Sample 2) (hs : Z.s < 1/8) (hd : (√(Z.d:ℝ))⁻¹ ≤ 1/4)
    (e : Rigidity.Labels Z.d)
    (he : ∀ i, 1 + ⟪Z.x (e (.inl i)),Z.x (e (.inr i))⟫ ≤ (√(Z.d:ℝ))⁻¹) :
    Z.b = 0 ∧ tr Z.K = ∑ i, (1 + ⟪Z.x (e (.inl i)),Z.x (e (.inr i))⟫) / 2 := by
  have hL i := partner_min Z.code hs hd (he i)
  have hR i : defect Z.x (e (.inr i)) = 1 + ⟪Z.x (e (.inl i)),Z.x (e (.inr i))⟫ := by
    rw [real_inner_comm]
    exact partner_min Z.code hs hd (by rw [real_inner_comm]; exact he i)
  have hb : Z.b = 0 := by
    by_contra! h
    let j := (⟨0,Nat.pos_of_ne_zero h⟩ : Fin Z.b)
    have hf := Z.p.far j
    obtain ⟨i,hi⟩ := e.surjective (Z.p.e (.inr j))
    rw [← hi] at hf
    cases i with
    | inl i => rw [hL] at hf; exact hf.not_ge (he i)
    | inr i => rw [hR] at hf; exact hf.not_ge (he i)
  refine ⟨hb,?_⟩
  have : IsEmpty (Fin Z.b) := by rw [hb]; infer_instance
  have ha := Z.p.account Z.code
  rw [show (∑ j, defect Z.x (Z.p.e (.inr j))) = 0 from sum_of_isEmpty _,add_zero,
    ← Fintype.sum_equiv e (fun i => defect Z.x (e i)) (defect Z.x) (fun _ => rfl),
    Fintype.sum_sum_type,← sum_add_distrib] at ha
  rw [trace_unprojected Z hb]
  apply mul_left_cancel₀ (show (4:ℝ) ≠ 0 by norm_num)
  rw [← ha,mul_sum]
  exact sum_congr rfl fun i _ => by rw [hL,hR]; ring

private lemma close_bound {d : ℕ} (hd : 10^15 ≤ d) {τ : ℝ}
    (hτ : τ ≤ 1 / 10^15 / ((d:ℝ)+1)) {u : ℝ} (hu : u/2 - base d ≤ 2000000000*τ) :
    u ≤ (√(d:ℝ))⁻¹ := by
  have hr : (10:ℝ)^15 ≤ d := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := by linarith
  have h1 : base d ≤ 1 / ((d:ℝ)+1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h2 : u ≤ 4 / ((d:ℝ)+1) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (d:ℝ)+1),
      (le_div_iff₀ (by positivity)).mp h1,(le_div_iff₀ (by positivity)).mp hτ]
  refine h2.trans ?_
  rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hr,Real.sq_sqrt hp.le,sq_nonneg (√(d:ℝ)-4)]

/-- The trace bound uses any valid gap, even if the chosen projection
was certified using a larger ceiling. -/
theorem trace_estimate_of_code (Z : Sample 2) (hd : 10^15 ≤ Z.d) (hs : Z.s < 1/8)
    {τ : ℝ} (hx : Code Z.x (base Z.d + τ)) (ht : τ ≤ 1/10^15/((Z.d:ℝ)+1)) :
    Z.b = 0 ∧ |1-tr Z.K| ≤ 1/2*((Z.d:ℝ)+1)*Z.d*τ +
      (2000000000*(Z.d*τ) + base Z.d) := by
  have hτ : 0 ≤ τ := by
    have h : base Z.d ≤ base Z.d + τ :=
      (Rigidity.twoExtraLower Z.d (by omega)).trans (rho_le (by omega) ⟨Z.x,hx⟩)
    linarith
  obtain ⟨e,h1,h2,_⟩ := Rigidity.stableMatching hd τ hτ ht Z.x hx
  have hδ : (√(Z.d:ℝ))⁻¹ ≤ 1/4 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (Real.le_sqrt_of_sq_le
      (by have hr : (10:ℝ)^15 ≤ Z.d := by exact_mod_cast hd
          linarith))
  obtain ⟨hb,he⟩ := trace_matching Z hs hδ e (fun i => close_bound hd ht (h1 i))
  refine ⟨hb,?_⟩
  have hm : ((Z.d:ℝ)+2)*base Z.d = 1 := mul_one_div_cancel (by positivity)
  have hpos : 0 ≤ base Z.d := by unfold base; positivity
  have h3 := (abs_sum_le_sum_abs _ _).trans h2
  rw [sum_sub_distrib,← he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one] at h3
  have hid : (1/2+2000000000/((Z.d:ℝ)+1))*(((Z.d:ℝ)+1)*Z.d*τ) =
      1/2*((Z.d:ℝ)+1)*Z.d*τ + 2000000000*(Z.d*τ) := by
    field_simp
  rw [hid,← base] at h3
  rw [abs_le]
  constructor <;> linarith only [hm,hpos,(abs_le.mp h3).1,(abs_le.mp h3).2]

/-- A finite bound retaining the coefficient 1/2 in front of the gap. -/
theorem trace_estimate (Z : Sample 2) (hd : 10^15 ≤ Z.d) (hs : Z.s < 1/8)
    (ht : excess Z ≤ 1/10^15/((Z.d:ℝ)+1)) :
    Z.b = 0 ∧ |1-tr Z.K| ≤ 1/2*((Z.d:ℝ)+1)*Z.d*excess Z +
      (2000000000*(Z.d*excess Z) + base Z.d) := by
  have hx : Code Z.x (base Z.d + excess Z) := by rw [excess,add_sub_cancel]; exact Z.code
  exact trace_estimate_of_code Z hd hs hx ht

end SC.Gap
