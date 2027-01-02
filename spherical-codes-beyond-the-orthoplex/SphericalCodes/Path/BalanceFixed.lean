import SphericalCodes.Path.BalanceBounds

/-! # Fixed column of the original coloring equation -/
noncomputable section
namespace SC.Path.Balance
open SC.Constructions Matrix
variable {m : ℕ} [NeZero m] {R L : ℝ} {e h g : ZMod m → ℝ}

def update (R : ℝ) (e h : ZMod m → ℝ) :=
  (2*R^2)⁻¹ • ((v e h ⋆ᵣ v e h) - h ⋆ᵣ h)

structure Solution (R L : ℝ) (e h : ZMod m → ℝ) : Prop where
  even : sym h
  small : len h ≤ 10*L
  eqn : (2*R^2) • h = (v e h ⋆ᵣ v e h) - h ⋆ᵣ h

lemma continuous_update (R : ℝ) (e : ZMod m → ℝ) : Continuous (update R e) := by
  have hc : Continuous (v e) := by unfold v; fun_prop
  exact (continuous_const (y := (2*R^2)⁻¹)).smul ((continuous_conv hc hc).sub
    (continuous_conv (continuous_id : Continuous (id : (ZMod m → ℝ) → ZMod m → ℝ)) continuous_id))

namespace Column
variable (p : Column R L e) (s : Size m R L)
include p s

lemma contract (hh : len h ≤ 10*L) (hg : len g ≤ 10*L) :
    len (update R e h - update R e g) ≤ len (h-g)/2 := by
  have hr := s.pos
  have h₁ := (sq_diff_len (p.v_op s hh) (p.v_op s hg)).trans
    (mul_le_mul_of_nonneg_left (v_sub p.sign h g) (by positivity))
  have h₂ := sq_diff_len (s.ball' hh) (s.ball' hg)
  rw [update,update,← smul_sub,len_smul,abs_of_pos (by positivity),
    inv_mul_le_iff₀ (by positivity),sub_sub_sub_comm]
  refine (len_sub _ _).trans ?_
  linarith only [h₁,h₂,mul_nonneg (sq_nonneg R) (len_nn (h-g))]

lemma invariant (hh : len h ≤ 10*L) : len (update R e h) ≤ 10*L := by
  have hr := s.pos
  have hl := s.lp
  have h₁ := p.contract s hh (show len (0:ZMod m → ℝ) ≤ 10*L by rw [len_zero]; positivity)
  rw [sub_zero] at h₁
  have h₂ : len (update R e 0) ≤ 4*L := by
    have he : v e 0 = (2:ℝ) • e := by simp [v]
    have hz : (0:ZMod m → ℝ) ⋆ᵣ 0 = 0 := by simp [cv]
    rw [update,he,hz,sub_zero,smul_cv,cv_smul,len_smul,abs_of_pos (by positivity),
      inv_mul_le_iff₀ (by positivity),len_smul,len_smul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [p.fourth s]
  have h₃ := len_add (update R e h - update R e 0) (update R e 0)
  rw [sub_add_cancel] at h₃
  linarith only [h₁,h₂,h₃,hh,hl]

theorem solve : ∃ h, Solution R L e h := by
  let S := {f : ZMod m → ℝ | len f ≤ 10*L ∧ sym f}
  have hs : IsClosed S := by
    refine (isClosed_le continuous_len continuous_const).inter ?_
    change IsClosed {f : ZMod m → ℝ | ∀ i, f (-i) = f i}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq (continuous_apply _) (continuous_apply _)
  have hk : IsCompact S := by
    apply (isCompact_Icc (a := fun _ : ZMod m => -(10*L)) (b := fun _ => 10*L)).of_isClosed_subset hs
    intro f hf
    exact ⟨fun i => (abs_le.mp ((len_apply f i).trans hf.1)).1,
      fun i => (abs_le.mp ((len_apply f i).trans hf.1)).2⟩
  have hl := s.lp
  have hn : S.Nonempty := ⟨0,by rw [len_zero]; positivity,fun _ => rfl⟩
  have hc : Continuous (fun f => len (update R e f - f)) :=
    continuous_len.comp ((continuous_update R e).sub continuous_id)
  obtain ⟨h, hh, hm⟩ := hk.exists_isMinOn hn hc.continuousOn
  have he := v_even p.sign.1 hh.2
  have hg : update R e h ∈ S := ⟨p.invariant s hh.1,((he.cv he).sub (hh.2.cv hh.2)).smul _⟩
  have hfix : update R e h = h := by
    by_contra hne
    exact (not_le_of_gt (half_lt_self (len_pos.mpr (sub_ne_zero.mpr hne))))
      ((hm hg).trans (p.contract s hg.1 hh.1))
  have hr := s.pos
  refine ⟨h,hh.2,hh.1,?_⟩
  have hmul := congrArg (fun x : ZMod m → ℝ => (2*R^2) • x) hfix.symm
  simpa only [update,smul_smul,mul_inv_cancel₀ (by positivity : 2*R^2 ≠ 0),one_smul] using hmul

end Column
end SC.Path.Balance
