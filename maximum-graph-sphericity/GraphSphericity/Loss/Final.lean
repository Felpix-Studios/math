import GraphSphericity.Loss.Table

/-! # The midpoint inequality forces the opposite sign of the cubic -/
noncomputable section
namespace GS.Loss
open GS.Odd
variable {p m k M B : ℝ}

private lemma weighted {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : 1 ≤ Real.sqrt a + Real.sqrt b) : 1 ≤ 7*a/5 + 7*b/2 := by
  linarith only [pow_le_pow_left₀ zero_le_one h 2,Real.sq_sqrt ha,Real.sq_sqrt hb,
    sq_nonneg (2*Real.sqrt a - 5*Real.sqrt b)]

/-- Exact expansion of the first radicand using the counts of the two sets. -/
lemma radicand (hp : 0 < p) (hm : m*p < 1) (hk : 2*k = m+1)
    (hM : 2*p*M = 1-(m-1)*p) (B : ℝ) :
    p*(1+2*(p*k/(1-m*p)))*(M+B)/C p =
      1/2 + (1+p)/C p*(p*B/(1-m*p)) + k*p^2/(C p*(1-m*p)) := by
  have hd : 0 < 1-p*m := by linarith only [hm]
  have hfac : 1 + 2*(p*k/(1-m*p)) = (1+p)/(1-m*p) := by
    field_simp
    linarith only [congrArg (fun t => p*t) hk]
  rw [hfac]
  unfold C
  field_simp
  linarith only [congrArg (fun t => (1+p)*t) hM,congrArg (fun t => p^2*t) hk]

lemma R_nonpos (hp : 0 < p) (hm : m*p < 1) (hk : 2*k = m+1) (hk0 : 0 ≤ k)
    (hM : 2*p*M = 1-(m-1)*p) (hM0 : 0 ≤ M) (hB : 0 ≤ B)
    (hcost : 2*H p*B ≤ T p - m*D p)
    (hmid : 1 ≤ Real.sqrt (p*(1+2*(p*k/(1-m*p)))*(M+B)/C p) +
      Real.sqrt (p*k/(1-m*p)*B)) :
    R m k p ≤ 0 := by
  have hd := sub_pos.mpr hm
  have hC : 0 < C p := by unfold C; positivity
  have h := weighted (by positivity) (by positivity) hmid
  rw [radicand hp hm hk hM] at h
  let V := p*B/(1-m*p)
  have hv : 0 ≤ V := by unfold V; positivity
  have hl : (1+p)/C p * V ≤ V :=
    mul_le_of_le_one_left hv ((div_le_one hC).mpr (by unfold C; linarith))
  have hu : k*p^2/(C p*(1-m*p)) ≤ k*p^2/(1-m*p) :=
    div_le_div_of_nonneg_left (by positivity) hd
      (le_mul_of_one_le_left hd.le (by unfold C; linarith))
  have he : p*k/(1-m*p)*B = k*V := by unfold V; ring
  have hv' : 3/35 ≤ (k+2/5)*V + 2/5*(k*p^2/(1-m*p)) := by
    rw [he] at h
    change 1 ≤ 7*(1/2 + (1+p)/C p*V + k*p^2/(C p*(1-m*p)))/5 + 7*(k*V)/2 at h
    linarith only [h,hl,hu]
  unfold V at hv'
  have hd' : 0 < 1-p*m := by linarith only [hm]
  field_simp at hv'
  unfold R
  linarith only [mul_le_mul_of_nonneg_left hv' (H_pos hp).le,
    mul_le_mul_of_nonneg_left hcost (show 0 ≤ (k+2/5)*p by positivity)]

/-- The final scalar contradiction in Section 4. -/
theorem contradiction {d m M k : ℕ} (hp : 0 < p) (hdp : 2*(d:ℝ)*p = 1)
    (hn : 2*M+m = 2*d+1) (hk : 2*k = m+1) (hm : m ≤ 11) (hmp : (m:ℝ)*p < 1)
    (hB : 0 ≤ B) (hcost : 2*H p*B ≤ T p - m*D p)
    (hmid : 1 ≤ Real.sqrt (p*(1+2*(p*k/(1-m*p)))*(M+B)/C p) +
      Real.sqrt (p*k/(1-m*p)*B)) : False := by
  have hn' : 2*(M:ℝ)+m = 2*d+1 := by exact_mod_cast hn
  have hM : 2*p*M = 1-((m:ℝ)-1)*p := by
    linarith only [hdp,congrArg (fun t => t*p) hn']
  exact (R_pos hp hm hk).not_ge (R_nonpos hp hmp (by exact_mod_cast hk)
    (Nat.cast_nonneg k) hM (Nat.cast_nonneg M) hB hcost hmid)

end GS.Loss
