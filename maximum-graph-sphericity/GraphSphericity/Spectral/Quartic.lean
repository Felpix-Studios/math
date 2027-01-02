import GraphSphericity.Spectral.Cubic

/-! # Comparing the quartic with its tangent and a cubic error term -/

noncomputable section
namespace GS.Spectral
open GS.Odd Finset

variable {p t z : ℝ}

def slope (p z : ℝ) := 4*z^3 - 2*A p*z

private lemma parameters (hp : 0 < p) (hp' : p ≤ 1/12) :
    1 ≤ v p ∧ v p ≤ 2 ∧ A p ≤ 6 ∧ 0 < α p := by
  unfold v L A ν α
  refine ⟨le_add_of_nonneg_right (by positivity),?_,by linarith,by positivity⟩
  linarith only [hp',pow_le_pow_left₀ hp.le hp' 2]

private lemma comparison (hp : 0 < p) (hp' : p ≤ 1/12)
    (hz : -1 ≤ z) (hz' : z ≤ 7/4) :
    z*(z+2*v p) + 3*v p^2 - A p ≤ α p*(z+2*v p) := by
  have hv := (parameters hp hp').1
  have h₁ : 3*v p^2 - A p ≤ 0 := by
    unfold v L A ν
    linarith only [hp',pow_le_pow_left₀ hp.le hp' 2,pow_le_pow_left₀ hp.le hp' 3,
      pow_le_pow_left₀ hp.le hp' 4]
  have h₂ : (7/4-α p)*(7/4+2*v p) + 3*v p^2 - A p ≤ 0 := by
    unfold α v L A ν
    linarith only [hp',pow_le_pow_left₀ hp.le hp' 2,pow_nonneg hp.le 3,pow_nonneg hp.le 4]
  rcases le_total z (α p) with h | h
  · linarith only [h₁,mul_le_mul_of_nonneg_right h (show 0 ≤ z+2*v p by linarith)]
  have hm := mul_le_mul (show z-α p ≤ 7/4-α p by linarith)
    (show z+2*v p ≤ 7/4+2*v p by linarith)
    (show 0 ≤ z+2*v p by linarith) (sub_nonneg.mpr (h.trans hz'))
  linarith only [hm,h₂]

theorem quartic_tangent (hp : 0 < p) (hp' : p ≤ 1/12)
    (hz : -1 ≤ z) (hz' : z ≤ 7/4) :
    F p z ≤ F p (v p) + slope p (v p)*(z-v p) + α p * gap (v p) z := by
  have h := mul_le_mul_of_nonneg_left (comparison hp hp' hz hz') (sq_nonneg (z-v p))
  unfold F slope gap
  unfold A at h ⊢
  linarith only [h]

/-- A secant above two has slope at least eight, whereas the tangent
at the mean has slope at least minus eight. -/
private lemma secant (hp : 0 < p) (hp' : p ≤ 1/12) (ht : 2 ≤ t) (hu : t ≤ L p) :
    F p t + slope p (v p)*(t-L p) ≤ F p (L p) := by
  obtain ⟨hv,_,ha,_⟩ := parameters hp hp'
  have h₁ : -8 ≤ slope p (v p) := by
    unfold slope
    linarith only [mul_nonneg (sq_nonneg (v p-1)) (show 0 ≤ v p+2 by linarith),
      mul_le_mul_of_nonneg_right ha (show 0 ≤ v p by linarith)]
  have h₂ : 8 ≤ (L p+t)*(L p^2+t^2-A p) := by
    have h₃ : 2 ≤ L p^2+t^2-A p := by
      linarith only [ha,pow_le_pow_left₀ (by norm_num) ht 2,
        pow_le_pow_left₀ (by norm_num) (ht.trans hu) 2]
    exact (show (8:ℝ) = 4*2 by norm_num).le.trans
      (mul_le_mul (by linarith) h₃ (by norm_num) (by linarith))
  have h := mul_nonneg (sub_nonneg.mpr hu) (show
      0 ≤ (L p+t)*(L p^2+t^2-A p) + slope p (v p) by linarith only [h₁,h₂])
  unfold F
  unfold A at h
  linarith only [h]

variable {ι : Type} {d : ℕ} {B : Finset ι} {u : ι → ℝ}

theorem Moments.quartic_bound (h : Moments d p t B u)
    (hp : 0 < p) (hp' : p ≤ 1/12) (hd : 2*p*d = 1) :
    F p t + ∑ i ∈ B, F p (u i) ≤ E d p := by
  obtain ⟨hv,hv',_,ha⟩ := parameters hp hp'
  have h₁ := sum_le_sum (s := B) fun i hi =>
    quartic_tangent hp hp' (h.range i hi).1 (h.seven_quarters hp hp' hd i hi).le
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,h.first,sum_const,nsmul_eq_mul,h.card] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (h.gaps.trans
    (budget_mono (hv'.trans h.lower) h.upper (by linarith))) ha.le
  have h₃ : d * v p = d + L p := by
    unfold v
    linear_combination L p * hd
  rw [h₃] at h₁
  unfold budget at h₂
  have h₄ := congrArg (fun y : ℝ => α p * 3 * v p^2 * y) h₃
  unfold E
  linarith only [h₁,h₂,h₄,secant hp hp' h.lower h.upper]

end GS.Spectral
