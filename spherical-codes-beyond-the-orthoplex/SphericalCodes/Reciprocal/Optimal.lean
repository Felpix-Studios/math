import SphericalCodes.Reciprocal.StableGram
import SphericalCodes.Constructions.AllOrders

/-! # Reciprocal approximation of every optimal code -/
noncomputable section
namespace SC.Reciprocal
open Matrix SC.Rigidity SC.Constructions EndStatement Filter
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {d : ℕ}

def defect (x : Fin (2*d+2) → Space d) (e : Labels d) (i : Idx d) : ℝ :=
  (1 + ⟪x (e (.inl i)),x (e (.inr i))⟫)/2 - s d

/-- Both kinds of error are controlled for the same matching. -/
def Approximation (x : Fin (2*d+2) → Space d) (a b : ℝ) : Prop :=
  ∃ (e : Labels d) (V : Matrix (Idx d) (Idx d) ℝ),
    V.IsSymm ∧ (∀ i, ∑ j, V i j = 0) ∧ (∀ i j, |V i j| ≤ 17600/m d) ∧
    (∑ i, |defect x e i|) ≤ a ∧ ‖gram ℝ (x ∘ e) - w d • block V‖ ≤ b

lemma simultaneous (hd : 10^15 ≤ d) (τ : ℝ) (ht : 0 ≤ τ)
    (hmt : τ ≤ 1 / 10^15 / m d)
    (x : Fin (2*d+2) → Space d) (h : Code x (s d + τ)) :
    Approximation x ((1/2 + 2000000000/m d) * (m d * d * τ))
      (219000 * min (m d^2 * τ) (Real.sqrt (m d * τ))) := by
  obtain ⟨e,p,hpx,hpy,hpt,hr,hB⟩ := stablePair hd τ ht hmt x h
  have hd' : (10:ℝ)^15 ≤ d := by exact_mod_cast hd
  have hm : (10:ℝ)^15 ≤ m d := by unfold m; linarith
  have hτ : m d * p.τ ≤ 1/10^15 := by
    rw [hpt,mul_comm]
    exact (le_div_iff₀ (by linarith : 0 < m d)).mp hmt
  obtain ⟨hsmall,hE⟩ := small_error p hm hτ hr hB
  refine ⟨e,centered (raw p),centered_symm (raw_symm p),centered_row _,?_,?_,?_⟩
  · intro i j
    refine (centered_entry (raw_entry p) i j).trans ?_
    rw [le_div_iff₀ (zero_lt_one.trans_le (m_ge d))]
    linarith only [hr]
  · simpa only [Pair.B,Pair.Δ,Pair.e_eq,Pair.Ξ,hpx,hpy,hpt,defect,m,add_sub_cancel_right] using
      (p.stable hm hτ hr hB).2.1
  · have he : x ∘ e = Sum.elim p.X p.Y := by
      rw [hpx,hpy]
      funext i; cases i <;> rfl
    rw [he]
    rw [hpt] at hE
    linarith only [full_error p hsmall,hE]

lemma Approximation.mono {x : Fin (2*d+2) → Space d} {a b c t : ℝ} (h : Approximation x a b)
    (ha : a ≤ c) (hb : b ≤ t) : Approximation x c t := by
  obtain ⟨e,V,hv,hr,hi,ha',hb'⟩ := h
  exact ⟨e,V,hv,hr,hi,ha'.trans ha,hb'.trans hb⟩

lemma root_m : Real.sqrt (m d)^2 = m d :=
  Real.sq_sqrt (zero_le_one.trans (m_ge d))

/-- The construction without the logarithm gives the rate m^(-3/2)
for both errors. -/
theorem optimal (hd : 10^15 ≤ d) (hr : 10^120 ≤ Real.sqrt (m d))
    (x : Fin (2*d+2) → Space d) (hx : Code x (ρ d (2*d+2))) :
    Approximation x (10^53 / (Real.sqrt (m d))^3) (10^53 / (Real.sqrt (m d))^3) := by
  let τ := ρ d (2*d+2) - s d
  have ht : 0 ≤ τ := sub_nonneg.mpr (twoExtraLower d (by omega))
  have hm : 0 < m d := zero_lt_one.trans_le (m_ge d)
  have hR : 0 < Real.sqrt (m d) := by positivity
  have he : (m d)^((7:ℝ)/2) = Real.sqrt (m d)^7 := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hm.le]
    congr 1; norm_num
  have hu : τ ≤ 10^47 / Real.sqrt (m d)^7 := by
    rw [← he]
    exact upper_no_log hr
  have hs : m d^2 * τ ≤ 10^47 / Real.sqrt (m d)^3 := by
    rw [le_div_iff₀ (by positivity)]
    have hg := (le_div_iff₀ (by positivity)).mp hu
    rw [show Real.sqrt (m d)^7 = Real.sqrt (m d)^3 * m d^2 by
      conv_rhs => arg 2; lhs; rw [← root_m]
      ring] at hg
    linarith only [hg]
  have hsmall : τ ≤ 1/10^15 / m d := by
    rw [le_div_iff₀ hm]
    have h1 : 10^62 ≤ Real.sqrt (m d)^3 :=
      (show (10:ℝ)^62 ≤ (10^120)^3 by norm_num).trans
        (pow_le_pow_left₀ (by positivity) hr 3)
    have h2 : 10^47 / Real.sqrt (m d)^3 ≤ 1/10^15 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [h1]
    linarith only [hs,h2,mul_le_mul_of_nonneg_right (m_ge d) (mul_nonneg hm.le ht)]
  have hcode : Code x (s d + τ) := by rw [show s d + τ = _ from add_sub_cancel _ _]; exact hx
  refine (simultaneous hd τ ht hsmall x hcode).mono ?_ ?_
  · have ha : 1/2 + 2000000000/m d ≤ 1 := by
      have hnd : (10:ℝ)^15 ≤ d := by exact_mod_cast hd
      rw [← le_sub_iff_add_le',div_le_iff₀ hm]
      unfold m; linarith only [hnd]
    have hb : m d * d * τ ≤ m d^2 * τ := by
      apply mul_le_mul_of_nonneg_right _ ht
      rw [sq]
      exact mul_le_mul_of_nonneg_left (by unfold m; simp) hm.le
    exact (mul_le_of_le_one_left (by positivity) ha).trans
      (hb.trans (hs.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))))
  · refine (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hs) (by norm_num)).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- Uniform little-o of the ceiling scale for both simultaneous errors. -/
theorem optimal_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ x : Fin (2*d+2) → Space d, Code x (ρ d (2*d+2)) →
      Approximation x (ε * s d) (ε * s d) := by
  have h := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (10^15), h.eventually (eventually_ge_atTop (10^120)),
    h.eventually (eventually_ge_atTop (2 * 10^53 / ε))] with d hd hr hεr
  have hdm : Real.sqrt d ≤ Real.sqrt (m d) := Real.sqrt_le_sqrt (by simp [m])
  have hr' := le_trans hr hdm
  have hm : 0 < m d := zero_lt_one.trans_le (m_ge d)
  have hs : 10^53 / (Real.sqrt (m d))^3 ≤ ε * s d := by
    have h1 := (div_le_iff₀ hε).mp (le_trans hεr hdm)
    rw [s,show (d:ℝ)+2 = m d + 1 by unfold m; ring,← mul_div_assoc,mul_one,
      div_le_div_iff₀ (by positivity) (by positivity),pow_succ _ 2,root_m]
    linarith only [mul_le_mul_of_nonneg_right h1 hm.le,m_ge d]
  exact fun x hx => (optimal hd hr' x hx).mono hs hs

end SC.Reciprocal
