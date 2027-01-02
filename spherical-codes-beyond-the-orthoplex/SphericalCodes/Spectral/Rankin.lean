import SphericalCodes.Spectral.Welch
import SphericalCodes.Affine.Padding

/-! # Rankin's orthoplex bound -/

noncomputable section
namespace SC.Spectral
open EndStatement Matrix Finset
open scoped RealInnerProductSpace

variable {d n k : ℕ} {s : ℝ} {x : Fin n → Space d}

/-- Sum the polynomial `(1+t)(t-s)` over the Gram entries. Its off-diagonal
terms are nonpositive, and the rank controls its quadratic term. -/
theorem rankin (h : Code x s) (hn : 0 < n) (hs : s ≤ 1) :
    (n:ℝ) - 2*d ≤ d*((n:ℝ)-2)*s := by
  let G := gram ℝ x
  have he (i j : Fin n) :
      G i j ^ 2 + (1-s) * G i j ≤ s + if i = j then 2*(1-s) else 0 := by
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl,show G i i = 1 from h.1 i]
      linarith
    rw [if_neg hij]
    have hl : -1 ≤ G i j := (abs_le.mp (code_abs h i j)).1
    have hu : G i j ≤ s := h.2 i j hij
    nlinarith
  have hb := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => he i j
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_fin,Fintype.sum_ite_eq] at hb
  have hsum : 0 ≤ ∑ i, ∑ j, G i j := by
    have hp : 0 ≤ ⟪∑ i, x i, ∑ i, x i⟫ := real_inner_self_nonneg
    rw [sum_inner] at hp
    simpa only [G,gram_apply,inner_sum] using hp
  have hf : frobSq G ≤ n * (n*s + 2*(1-s)) := by
    unfold frobSq
    linarith only [hb,mul_nonneg (sub_nonneg.mpr hs) hsum]
  have ht : G.trace = (n:ℝ) := by
    simp only [trace_sum,G,gram_apply,h.1]
    simp
  have hr := (trace_sq_rank (isHermitian_gram ℝ x)).trans
    (mul_le_mul (Nat.cast_le.mpr (gram_rank_le x)) hf (frobSq_nn _) (Nat.cast_nonneg _))
  change G.trace ^ 2 ≤ _ at hr
  rw [ht] at hr
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0:ℝ) < n)
  linarith only [hr]

theorem rho_orthoplex (hd : 2 ≤ d) : ρ d (2*d) = 0 := by
  obtain ⟨z,hz⟩ := Affine.orthoplex d
  let e := (Fintype.equivFinOfCardEq
    (show Fintype.card (Fin d ⊕ Fin d) = 2*d by simp [two_mul])).symm
  have hu : ρ d (2*d) ≤ 0 := rho_le (by omega) ⟨_,code_comp hz e.injective⟩
  obtain ⟨x,hx⟩ := feasible_rho (show 0 < d by omega) (show 2 ≤ 2*d by omega)
  have hr := rankin hx (by omega) (hu.trans zero_le_one)
  have hp : (2:ℝ) < ↑(2*d) := by exact_mod_cast (show 2 < 2*d by omega)
  apply hu.antisymm
  apply nonneg_of_mul_nonneg_right _ (mul_pos (Nat.cast_pos.mpr (show 0 < d by omega))
    (sub_pos.mpr hp))
  simpa only [Nat.cast_mul,Nat.cast_ofNat,sub_self] using hr

theorem rho_pos (hd : 0 < d) (hk : 0 < k) : 0 < ρ d (2*d+k) := by
  obtain ⟨x,hx⟩ := feasible_rho hd (show 2 ≤ 2*d+k by omega)
  by_contra! hs
  have hr := rankin hx (by omega) (hs.trans zero_le_one)
  have hn : (2:ℝ) ≤ ↑(2*d+k) := by exact_mod_cast (show 2 ≤ 2*d+k by omega)
  have hl := hr.trans (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hn)) hs)
  exact (show (2:ℝ)*d < ↑(2*d+k) by exact_mod_cast (show 2*d < 2*d+k by omega)).not_ge
    (sub_nonpos.mp hl)

end SC.Spectral
