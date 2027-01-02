import SphericalCodes.Path.BalanceFixed

/-! # Off-diagonal and endpoint estimates -/
noncomputable section
namespace SC.Path.Balance
open SC.Constructions Matrix
variable {m : ℕ} [NeZero m] {R L : ℝ} {e h : ZMod m → ℝ}

def total (e h : ZMod m → ℝ) := ∑ i, v e h i

lemma total_eq (e h : ZMod m → ℝ) : total e h = 2 * (∑ i, e i) - e ⬝ᵥ h := by
  simp only [total,v,Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,
    Finset.sum_sub_distrib,← Finset.mul_sum,dotProduct]

namespace Solution
variable (q : Solution R L e h) (p : Column R L e) (s : Size m R L)
include q p s

lemma entry (i : ZMod m) (hi : i ≠ 0) : |h i| ≤ 100*L/R := by
  have hr := s.pos
  have hl := s.lp
  let u := (2:ℝ) • e
  have h₁ : |(v e h ⋆ᵣ v e h - u ⋆ᵣ u) i| ≤ 5*R * (10*L) := by
    rw [cv_sq_sub]
    have ha : len (v e h + u) ≤ 5*R := by
      apply (len_add _ _).trans
      rw [show u = _ from rfl,len_smul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith only [p.v_len s q.small,p.sign_len s]
    exact (cv_abs _ _ _).trans (mul_le_mul ha ((v_error p.sign h).trans q.small)
      (len_nn _) (by positivity))
  have h₂ : |(u ⋆ᵣ u) i| ≤ 4*(L*R) := by
    unfold u
    rw [smul_cv,cv_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,abs_mul,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [p.off i hi]
  have h₃ := (cv_abs h h i).trans (mul_self_le_mul_self (len_nn _) q.small)
  have he := congrFun q.eqn i
  change 2*R^2 * h i = (v e h ⋆ᵣ v e h) i - (h ⋆ᵣ h) i at he
  have h₄ := abs_sub ((v e h ⋆ᵣ v e h) i) ((h ⋆ᵣ h) i)
  rw [← he,abs_mul,abs_of_pos (show 0 < 2*R^2 by positivity)] at h₄
  rw [Pi.sub_apply,abs_le] at h₁
  have h₅ : |(v e h ⋆ᵣ v e h) i| ≤ 5*R * (10*L) + 4*(L*R) := by
    rw [abs_le] at h₂ ⊢
    constructor <;> linarith only [h₁,h₂]
  rw [le_div_iff₀ hr]
  apply (mul_le_mul_iff_right₀ hr).mp
  linarith only [h₃,h₄,h₅,mul_le_mul_of_nonneg_right s.lsmall hl.le,mul_pos hl hr]

lemma sign_conv : len (e ⋆ᵣ v e h) ≤ 15*L*R^2 := by
  have hp := s.pos
  have hl := s.lp
  have ha := (p.operator s (v e h - (2:ℝ) • e)).trans
    (mul_le_mul_of_nonneg_left ((v_error p.sign h).trans q.small) (by positivity))
  rw [cv_sub,cv_smul] at ha
  have hb := len_add (e ⋆ᵣ v e h - (2:ℝ) • (e ⋆ᵣ e)) ((2:ℝ) • (e ⋆ᵣ e))
  rw [sub_add_cancel,len_smul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hb
  linarith only [ha,hb,p.fourth s,mul_pos hl (sq_pos_of_pos hp)]

/-- The main term in the scaled row sum is the cubic statistic. -/
lemma endpoint : |2*R^2 * total e h + 4 * cubic e| ≤ 400*L^2*R^2 := by
  have hp := s.pos
  have hl := s.lp
  let u := (2:ℝ) • e
  have hu : sym u := p.sign.1.smul _
  have hv := v_even p.sign.1 q.even
  have hu₁ : len (e ⋆ᵣ (v e h + u)) ≤ 20*L*R^2 := by
    rw [cv_add]
    refine (len_add _ _).trans ?_
    unfold u
    rw [cv_smul,len_smul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [q.sign_conv p s,p.fourth s,mul_pos hl (sq_pos_of_pos hp)]
  have h₁ : |e ⬝ᵥ (v e h ⋆ᵣ v e h - u ⋆ᵣ u)| ≤ 200*L^2*R^2 := by
    rw [cv_sq_sub,(hv.add hu).dot_cv e,cv_comm (v e h + u) e]
    refine (abs_dot _ _).trans ?_
    exact (mul_le_mul hu₁ ((v_error p.sign h).trans q.small) (len_nn _) (by positivity)).trans_eq
      (by ring)
  have h₂ : |e ⬝ᵥ (h ⋆ᵣ h)| ≤ 100*L^2*R^2 := by
    rw [q.even.dot_cv e,cv_comm]
    have hm := (s.conv e h).trans (mul_le_mul (p.sign_len s) (mul_le_mul_of_nonneg_left
      q.small hp.le) (mul_nonneg hp.le (len_nn _)) hp.le)
    exact (abs_dot _ _).trans ((mul_le_mul hm q.small (len_nn _) (by positivity)).trans_eq (by ring))
  have h₃ : |2*R^2 * (2 * ∑ i, e i)| ≤ 8*R^2 := by
    rw [abs_mul,abs_of_pos (show 0 < 2*R^2 by positivity),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [mul_le_mul_of_nonneg_left p.total (sq_nonneg R)]
  have he : 2*R^2 * (e ⬝ᵥ h) = e ⬝ᵥ (v e h ⋆ᵣ v e h) - e ⬝ᵥ (h ⋆ᵣ h) := by
    rw [← smul_eq_mul,← dotProduct_smul,q.eqn,dotProduct_sub]
  have he' : e ⬝ᵥ (u ⋆ᵣ u) = 4 * cubic e := by
    unfold u cubic
    rw [smul_cv,cv_smul,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    ring
  rw [dotProduct_sub,he'] at h₁
  rw [total_eq,mul_sub,he]
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [h₁,h₂,h₃,
    mul_le_mul_of_nonneg_right (s.one.trans s.l2) (sq_nonneg R),sq_nonneg R]

end Solution
end SC.Path.Balance
