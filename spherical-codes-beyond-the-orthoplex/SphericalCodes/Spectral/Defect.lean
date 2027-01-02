import SphericalCodes.Spectral.Bounds
import SphericalCodes.Spectral.Finite
import SphericalCodes.Pairing.Basic

/-! # The total defect for arbitrary excess -/
noncomputable section
namespace SC.Spectral
open EndStatement Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

variable {d n k : ℕ} {s : ℝ} {x : Fin n → Space d}

private lemma row_bound (h : Code x s) (hn : 1 < n) (i : Fin n) :
    SC.defect x i ≤ 1+s := by
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j,hj⟩ := exists_ne i
  exact (defect_le x i j).trans (add_le_add_right (h.2 _ _ hj.symm) _)

private lemma combine {n p L : ℝ} (hn : 1 ≤ n) (hp : 0 ≤ p) (he : L = 1 + n*p) :
    n*(1+2*p)^2 - n + 2*((L^2-1)^2 + (1+L)*L^3) ≤ 10*L^4 := by
  have hl : 1 ≤ L := by nlinarith
  have h : 1+p ≤ L := by nlinarith
  have h₁ : n*(1+2*p)^2 - n ≤ 4*L^2 := by
    nlinarith only [mul_le_mul (show n*p ≤ L by linarith) h (by positivity) (by linarith)]
  have h₂ : (L^2-1)^2 ≤ L^4 := by nlinarith [one_le_pow₀ hl (n := 2)]
  linarith only [h₁,h₂,pow_le_pow_right₀ hl (by decide : 2 ≤ 4),
    pow_le_pow_right₀ hl (by decide : 3 ≤ 4)]

/-- Corollary 2.3 with an absolute constant and no restriction on the excess. -/
theorem total_defect (h : Code x s) (hn : n = 2*d+k) (hk : 0 < k)
    (hs : 0 < s) (hs' : s < 1) :
    (∑ i, SC.defect x i) ≤ 10 * (1 + n * (s/(1-s)))^4 := by
  have hn' : 1 < n := by
    by_cases hd : d = 0
    · subst d
      let i : Fin n := ⟨0,by omega⟩
      have h1 := h.1 i
      simp [show x i = 0 from Subsingleton.elim _ _] at h1
    omega
  let p := s / (1-s)
  let L := 1 + (Fintype.card (Fin n):ℝ)*p
  have hp : 0 ≤ p := (div_pos hs (sub_pos.mpr hs')).le
  have hl : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hpos := posSemidef_gram ℝ x
  have hN : Fintype.card (Fin n) = 2*d+k := by simpa
  have hr := gram_rank_le x
  have hd : ∀ i, gram ℝ x i i = 1 := h.1
  have hc : ∀ i j, i ≠ j → gram ℝ x i j ≤ s := h.2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,h₂,_,_⟩ := shift_spectrum hs hs' hpos hd hc hr hN hk
  rw [pow_two] at h₂
  have h₃ := shift_cube hs hs' hpos hd hc hr hN
  have h₄ := fourth_moment (shift_h s _ hpos) (shift_num_above hs' hpos) hl
    (shift_abs_bound hs hs' hpos hd hc)
  refine (defect hs hs' hpos hd hc _ (defect_nonneg h)
    (fun i j _ => defect_le x i j) (row_bound h hn')).trans ?_
  have hcomb := combine (p := p) (L := L)
    (show 1 ≤ (Fintype.card (Fin n):ℝ) by simpa using (show (1:ℝ) ≤ n by exact_mod_cast hn'.le)) hp rfl
  conv_rhs => rw [← Fintype.card_fin n]
  linarith! only [h₂,h₄,hcomb,
    mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 1+L by linarith),
    mul_nonneg (show 0 ≤ 1+L by linarith) (Nat.cast_nonneg (α := ℝ) k)]

/-- The finite assertion of Corollary 2.3 with the stronger defect bound of Lemma 3.2. -/
theorem finite_defect (hd : 10^6 ≤ d) (hn : n = 2*d+2)
    (h : Code x (1/((d:ℝ)+2))) : ‖gram ℝ x‖ ≤ 6 ∧ (∑ i, SC.defect x i) ≤ 147 := by
  let s := 1/((d:ℝ)+2)
  have hs : 0 < s := by unfold s; positivity
  have hs' : s < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hΛ : 1 + Fintype.card (Fin n) * (s/(1-s)) = 3 := by
    have hp : s/(1-s) = 1/((d:ℝ)+1) := by
      rw [div_eq_div_iff (sub_pos.mpr hs').ne' (by positivity)]
      unfold s
      field_simp
      ring
    rw [hp,Fintype.card_fin,hn]
    push_cast
    field_simp
    ring
  have hpos := posSemidef_gram ℝ x
  have hG : ∀ i, gram ℝ x i i = 1 := h.1
  have hc : ∀ i j, i ≠ j → gram ℝ x i j ≤ s := h.2
  constructor
  · linarith only [gram_opNorm hs hs' hpos hG hc,hs,
      congrArg (fun t => 2*(1-s)*t) hΛ]
  have he : ((d:ℝ)+2)*s ≤ 1.00000000001 := by unfold s; field_simp; norm_num
  exact (normalized _ d s hd (by simpa) hs he hpos (gram_rank_le x) hG hc _
    (defect_nonneg h) (fun i j _ => defect_le x i j) (row_bound h (by omega))).2

end SC.Spectral
