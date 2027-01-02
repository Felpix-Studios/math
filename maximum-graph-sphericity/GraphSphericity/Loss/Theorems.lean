import GraphSphericity.Loss.Budget
import GraphSphericity.Loss.Final
import GraphSphericity.Spectral.Estimate
import GraphSphericity.Midpoint.Theorems

/-! # The odd spherical code bound -/

noncomputable section
namespace GS.Loss
open EndStatement GS.Odd GS.Spectral GS.Midpoint

/-- The quartic trace bound forces the right hand side of the midpoint
inequality strictly below one. -/
theorem obstruction {d : ℕ} {x : Fin (2*d+1) → Space d} (hd : 1 ≤ d)
    (hx : Code x (ceiling d)) :
    let p := param d
    ∃ (M m k : ℕ) (R : Matching (shift (ceiling d) x) (b p) M m),
      2*k = m+1 ∧ (m:ℝ)*p < 1 ∧
      Real.sqrt (p*(1+2*(p*k/(1-m*p)))*(M+R.loss p)/C p) +
        Real.sqrt (p*k/(1-m*p)*R.loss p) < 1 := by
  obtain ⟨_,hp,h12,hq⟩ := estimate hd hx
  have hdp : 2*(d:ℝ)*param d = 1 := by linarith only [param_eq hd]
  obtain ⟨M,m,⟨R⟩⟩ := extract hx (ceiling_pos d) (ceiling_lt hd) (ratio hd) hp h12
  have hC := shift_le hx hd
  obtain ⟨hcost,hm,hmp⟩ := budget hp h12 hdp (shift_symm _ _) (shift_nonneg hx (ceiling_lt hd))
    hC hq R
  have hk : 2*((m+1)/2) = m+1 := by have := R.count; omega
  refine ⟨M,m,(m+1)/2,R,hk,hmp,?_⟩
  exact lt_of_not_ge (contradiction hp hdp R.count hk hm hmp (R.loss_nonneg hp hC) hcost)

/-- No 2d+1 unit vectors in dimension d meet the ceiling 1/(2d+1). -/
theorem odd {d : ℕ} (hd : 1 ≤ d) (x : Fin (2*d+1) → Space d) :
    ¬ Code x (1 / ((2*d+1:ℕ):ℝ)) := by
  intro h
  have hx : Code x (ceiling d) := by simpa [ceiling] using h
  obtain ⟨M,m,k,R,hk,hm,hu⟩ := obstruction hd hx
  exact hu.not_ge (midpoint hx (ceiling_pos d) (ceiling_lt hd) (ratio hd) (param_pos hd) R hk hm)

end GS.Loss
