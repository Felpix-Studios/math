import SphericalCodes.Growth.Lower
import SphericalCodes.Spectral.Antipodal
import SphericalCodes.Affine.Theorems

/-! # The two upper bounds meet the signed lower bound -/

noncomputable section
namespace SC
open Filter EndStatement Asymptotics
open scoped Topology

def branch (d k : ℕ) : ℝ := min (Real.sqrt ((k:ℝ)/2) / d) (1/(2*Affine.scale d))

theorem branch_pos {d k : ℕ} (hd : 0 < d) (hk : 0 < k) : 0 < branch d k := by
  have := Affine.scale_pos hd
  unfold branch
  positivity

lemma branch_lower (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1) :
    ∀ᶠ d : ℕ in atTop, ∀ k : ℕ, 0 < k → (1-ε) * branch d k ≤ ρ d (2*d+k) := by
  filter_upwards [Growth.lower_uniform ε he] with d h
  intro k hk
  refine le_trans ?_ (h k hk)
  have hceil : (k:ℝ)/2 ≤ (↑((k+1)/2 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    exact_mod_cast (show k ≤ (k+1)/2*2 by omega)
  exact mul_le_mul_of_nonneg_left (min_le_min
    (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hceil) (Nat.cast_nonneg _)) le_rfl)
    (sub_nonneg.mpr he')

theorem branch_upper (pr : Affine.PrimeSupply) (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (ho : (fun d => (k d:ℝ)) =o[atTop] Affine.scale) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ρ d (2*d+k d) ≤ (1+ε) * branch d (k d) := by
  have hol : (fun d => (k d:ℝ)) =o[atTop] (fun d => (d:ℝ)) := by
    refine ho.trans_isBigO (isBigO_iff.mpr ⟨1,?_⟩)
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
    simp only [Affine.scale, Real.norm_eq_abs, one_mul, Nat.abs_cast,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    simpa using Real.rpow_le_rpow_of_exponent_le hd' (by norm_num : (3:ℝ)/4 ≤ 1)
  filter_upwards [Spectral.antipodal pr k hk hol ε he, eventually_gt_atTop 0,
    Affine.shifted_upper pr k 0 le_rfl zero_le_one ho.tendsto_div_nhds_zero (ε/2) (by positivity)]
    with d h1 hd h2
  have hp := Affine.scale_pos hd
  rw [branch, mul_min_of_nonneg _ _ (by positivity : 0 ≤ 1 + ε)]
  refine le_min h1 ?_
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  change Affine.scale d * _ ≤ _ at h2
  linarith

theorem phase (pr : Affine.PrimeSupply) : PhaseTransition := by
  intro k hk ho
  change (fun d => ρ d (2*d+k d)) ~[atTop] fun d => branch d (k d)
  have hpos : ∀ᶠ d in atTop, 0 < branch d (k d) := by
    filter_upwards [eventually_gt_atTop 0,hk.eventually (eventually_gt_atTop 0)] with d hd h
    exact branch_pos hd h
  rw [isEquivalent_iff_tendsto_one (hpos.mono fun _ h => h.ne')]
  apply tendsto_order.mpr
  constructor
  · intro r hr
    let ε := min (1/2:ℝ) ((1-r)/2)
    have he : 0 < ε := by unfold ε; exact lt_min (by norm_num) (by linarith)
    have he' : ε ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
    filter_upwards [branch_lower ε he he',hpos,hk.eventually (eventually_gt_atTop 0)] with d h hp hd
    rw [Pi.div_apply, lt_div_iff₀ hp]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right
      (show r < 1-ε by linarith [(min_le_right (1/2:ℝ) ((1-r)/2) : ε ≤ _)]) hp) (h _ hd)
  · intro r hr
    filter_upwards [branch_upper pr k hk ho ((r-1)/2) (by linarith),hpos] with d h hp
    rw [Pi.div_apply, div_lt_iff₀ hp]
    exact lt_of_le_of_lt h (mul_lt_mul_of_pos_right (by linarith) hp)

lemma scale_mul {d : ℕ} :
    Affine.scale d * Real.sqrt (Real.sqrt d) = (d:ℝ) := by
  rw [Affine.scale_eq, mul_assoc, Real.mul_self_sqrt (by positivity),Real.mul_self_sqrt (by positivity)]

theorem uniform_order (pr : Affine.PrimeSupply) : UniformOrder := by
  intro γ Γ hγ hΓ
  obtain ⟨C,hC,hu⟩ := Affine.uniform_upper pr Γ hΓ
  let c := min (Real.sqrt (γ/2)) (1/2)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨(1-1/2)*c, C, by exact mul_pos (by norm_num) hc, hC, ?_⟩
  filter_upwards [branch_lower (1/2) (by norm_num) (by norm_num), hu, eventually_gt_atTop 0]
    with d hl hu hd
  intro k hk hk'
  have hs := Affine.scale_pos hd
  have hk0 : 0 < k := by exact_mod_cast (show (0:ℝ) < k from lt_of_lt_of_le (by positivity) hk)
  change _ ≤ Affine.scale d * _ ∧ Affine.scale d * _ ≤ C
  refine ⟨?_, (le_div_iff₀' hs).mp (hu k hk')⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (hl _ hk0) hs.le)
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1-1/2)
  rw [branch,mul_min_of_nonneg _ _ hs.le]
  apply le_min
  · refine (min_le_left _ _).trans ?_
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0:ℝ) < d)]
    have hx : Real.sqrt (γ/2)*Real.sqrt (Real.sqrt d) ≤ Real.sqrt ((k:ℝ)/2) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hxs := mul_le_mul_of_nonneg_left hx hs.le
    rw [mul_left_comm,scale_mul] at hxs
    exact hxs
  · refine (min_le_right _ _).trans ?_
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith

end SC
