import SphericalCodes.First.Sign

/-! # The four kernel inequalities tested on signed functions -/
noncomputable section
namespace SC.First
open SC.Kernel ContinuousLinearMap
open scoped RealInnerProductSpace
variable {D A K B : Op} {c : ℝ}

def Four (D A K : Op) (c : ℝ) : Prop :=
  ∀ σ τ : ℝ, |σ| = 1 → |τ| = 1 →
    Upper (K + σ • star A + τ • A - (σ*τ) • D) c

lemma four_test (h : Four D A K c) (f g : H) :
    ⟪|f|,K |g|⟫ + ⟪f,star A |g|⟫ + ⟪|f|,A g⟫ - ⟪f,D g⟫ ≤
    c * ⟪|f|,one⟫ * ⟪|g|,one⟫ := by
  have h₁ := h 1 1 (by norm_num) (by norm_num) f⁺ g⁺ (posPart_nonneg _) (posPart_nonneg _)
  have h₂ := h 1 (-1) (by norm_num) (by norm_num) f⁺ g⁻ (posPart_nonneg _) (negPart_nonneg _)
  have h₃ := h (-1) 1 (by norm_num) (by norm_num) f⁻ g⁺ (negPart_nonneg _) (posPart_nonneg _)
  have h₄ := h (-1) (-1) (by norm_num) (by norm_num) f⁻ g⁻ (negPart_nonneg _) (negPart_nonneg _)
  have ht := add_le_add (add_le_add h₁ h₂) (add_le_add h₃ h₄)
  suffices hh : ⟪f⁺ + f⁻,K (g⁺ + g⁻)⟫ + ⟪f⁺ - f⁻,star A (g⁺ + g⁻)⟫ +
      ⟪f⁺ + f⁻,A (g⁺ - g⁻)⟫ - ⟪f⁺ - f⁻,D (g⁺ - g⁻)⟫ ≤
      c * ⟪f⁺+f⁻,one⟫ * ⟪g⁺+g⁻,one⟫ by
    simpa only [posPart_add_negPart,posPart_sub_negPart] using hh
  simp only [add_apply,sub_apply,smul_apply,map_add,map_sub,inner_add_left,inner_add_right,
    inner_sub_left,inner_sub_right,real_inner_smul_right] at ht ⊢
  linarith only [ht]

lemma four_avg (h : Four D A K c) (f g : H) :
    ⟪|f|,K |g|⟫ + ⟪f,D g⟫ ≤ c * ⟪|f|,one⟫ * ⟪|g|,one⟫ := by
  have h₁ := four_test h f (-g)
  have h₂ := four_test h (-f) g
  simp only [abs_neg,map_neg,inner_neg_left,inner_neg_right] at h₁ h₂
  linarith only [h₁,h₂]

lemma four_of_test (h : ∀ f g : H, ⟪|f|,K |g|⟫ + ⟪f,star A |g|⟫ + ⟪|f|,A g⟫ - ⟪f,D g⟫ ≤
    c * ⟪|f|,one⟫ * ⟪|g|,one⟫) : Four D A K c := by
  intro σ τ hσ hτ f g hf hg
  have ha : |σ • f| = f := by
    rcases eq_or_eq_neg_of_abs_eq (hσ.trans (abs_one (α := ℝ)).symm) with hq|hq <;>
      simp [hq,abs_of_nonneg hf]
  have hb : |τ • g| = g := by
    rcases eq_or_eq_neg_of_abs_eq (hτ.trans (abs_one (α := ℝ)).symm) with hq|hq <;>
      simp [hq,abs_of_nonneg hg]
  have ht := h (σ • f) (τ • g)
  simp only [ha,hb,add_apply,sub_apply,smul_apply,map_smul,inner_add_right,
    inner_sub_right,real_inner_smul_right,real_inner_smul_left,mul_assoc] at ht ⊢
  linarith only [ht]

lemma op_apply (A B : Op) (x : H) : (A * B) x = A (B x) := rfl

lemma four_orient (h : Four D A K c) (u : Sign) :
    Four (u.op * D * u.op) (A * u.op) K c := by
  apply four_of_test
  intro f g
  simpa only [star_mul,u.op_star,op_apply,← u.op_move,u.abs_op] using four_test h (u.op f) (u.op g)

lemma bound_test (h : Bound B c) (f g : H) :
    |⟪f,B g⟫| ≤ c * ⟪|f|,one⟫ * ⟪|g|,one⟫ := by
  have h₁ := h.1 f⁺ g⁺ (posPart_nonneg _) (posPart_nonneg _)
  have h₂ := h.2 f⁺ g⁻ (posPart_nonneg _) (negPart_nonneg _)
  have h₃ := h.2 f⁻ g⁺ (negPart_nonneg _) (posPart_nonneg _)
  have h₄ := h.1 f⁻ g⁻ (negPart_nonneg _) (negPart_nonneg _)
  have h₅ := h.2 f⁺ g⁺ (posPart_nonneg _) (posPart_nonneg _)
  have h₆ := h.1 f⁺ g⁻ (posPart_nonneg _) (negPart_nonneg _)
  have h₇ := h.1 f⁻ g⁺ (negPart_nonneg _) (posPart_nonneg _)
  have h₈ := h.2 f⁻ g⁻ (negPart_nonneg _) (negPart_nonneg _)
  suffices hh : |⟪f⁺ - f⁻,B (g⁺ - g⁻)⟫| ≤ c * ⟪f⁺+f⁻,one⟫ * ⟪g⁺+g⁻,one⟫ by
    simpa only [posPart_sub_negPart,posPart_add_negPart] using hh
  simp only [neg_apply,map_sub,inner_add_left,inner_sub_left,inner_sub_right,inner_neg_right]
    at h₂ h₃ h₅ h₈ ⊢
  exact abs_le.mpr ⟨by linarith only [h₅,h₆,h₇,h₈],by linarith only [h₁,h₂,h₃,h₄]⟩

lemma bound_iff : Bound B c ↔
    ∀ f g : H, 0 ≤ f → 0 ≤ g → |⟪f,B g⟫| ≤ c * ⟪f,one⟫ * ⟪g,one⟫ := by
  constructor
  · intro h f g hf hg
    simpa only [abs_of_nonneg hf,abs_of_nonneg hg] using bound_test h f g
  · intro h
    refine ⟨fun f g hf hg => (abs_le.mp (h f g hf hg)).2,?_⟩
    intro f g hf hg
    rw [neg_apply,inner_neg_right]
    exact neg_le.mp (abs_le.mp (h f g hf hg)).1

lemma bound_conj (h : Bounded B) (u : Sign) : Bounded (u.op * B * u.op) := by
  obtain ⟨c,hc,hb⟩ := h
  refine ⟨c,hc,bound_iff.mpr ?_⟩
  intro f g hf hg
  simpa only [op_apply,← u.op_move,u.abs_op,abs_of_nonneg hf,abs_of_nonneg hg] using
    bound_test hb (u.op f) (u.op g)

lemma bound_right (h : Bounded B) (u : Sign) : Bounded (B * u.op) := by
  obtain ⟨c,hc,hb⟩ := h
  refine ⟨c,hc,bound_iff.mpr ?_⟩
  intro f g hf hg
  simpa only [op_apply,u.abs_op,abs_of_nonneg hf,abs_of_nonneg hg] using bound_test hb f (u.op g)

end SC.First
