import SphericalCodes.Capacity.One
import SphericalCodes.Fixed.Limits
import SphericalCodes.Pairing.Approx
import SphericalCodes.Bounds.Exact

/-! # The bounded jumps of the capacity -/

noncomputable section
namespace SC.Capacity
open Filter EndStatement Fixed
open scoped Topology Classical

theorem kappa_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : kappa a ≤ kappa b := by
  apply le_of_tendsto_of_tendsto (paired SC.approx_exists ha).2
    (paired SC.approx_exists (ha.trans hab)).2
  filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
  exact mul_le_mul_of_nonneg_left (SC.rho_mono hd (by omega) (by omega)) (Nat.cast_nonneg _)

private theorem first_above (c : ℝ) (hne : ∀ h : ℕ, 1 ≤ h → c ≠ kappa h) :
    ∃ j : ℕ, jump kappa c = 2*j ∧ (1 ≤ j → kappa j < c) ∧ c < kappa (j+1) := by
  have hex : ∃ h : ℕ, 1 ≤ h ∧ c < kappa h := by
    obtain ⟨h,hh⟩ := exists_nat_gt (c^2)
    have hh' : 1 ≤ h := by exact_mod_cast (show (0:ℝ) < h by nlinarith)
    refine ⟨h,hh',lt_of_lt_of_le ?_ (kappa_lower hh')⟩
    nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) h), Real.sqrt_nonneg (h:ℝ), hh]
  let n := Nat.find hex
  have hn : 1 ≤ n ∧ c < kappa n := Nat.find_spec hex
  have hh (a : ℕ) (ha : 1 ≤ a) (han : a < n) : kappa a < c := by
    apply lt_of_le_of_ne _ (hne a ha).symm
    exact le_of_not_gt fun h => Nat.find_min hex han ⟨ha,h⟩
  have hs : {h : ℕ | 1 ≤ h ∧ kappa h < c} = Set.Icc 1 (n-1) := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨ha,hc⟩
      refine ⟨ha, ?_⟩
      by_contra! h
      exact (hn.2.trans_le (kappa_mono hn.1 (by omega : n ≤ a))).not_ge hc.le
    · exact fun h => ⟨h.1, hh a h.1 (by omega)⟩
  refine ⟨n-1, ?_, fun h => hh _ h (by omega), ?_⟩
  · rw [jump, hs, Set.ncard_Icc_nat]
    omega
  rw [Nat.sub_add_cancel hn.1]
  exact hn.2

theorem bounded_jump (s : ℕ → ℝ) (c : ℝ) (hs : ∀ᶠ d in atTop, 0 ≤ s d)
    (hlim : Tendsto (fun d : ℕ => (d:ℝ)*s d) atTop (𝓝 c))
    (hne : ∀ h : ℕ, 1 ≤ h → c ≠ kappa h) :
    ∀ᶠ d in atTop, excess d (s d) = jump kappa c := by
  obtain ⟨j,hj,hlo,hhi⟩ := first_above c hne
  have hl : ∀ᶠ d in atTop, 2*j ≤ excess d (s d) := by
    by_cases h : 1 ≤ j
    · filter_upwards [hs, eventually_gt_atTop (0 : ℕ),
        (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (c+1)),
        hlim.eventually_le_const (show c < c+1 by linarith),
        (paired SC.approx_exists h).2.eventually_lt hlim (hlo h)] with d hsd hd hdc hds he
      have hp : (0:ℝ) < d := by exact_mod_cast hd
      have ht : s d < 1 := by nlinarith
      exact (le_excess_iff_rho hd hsd ht).mpr (le_of_mul_le_mul_left he.le hp)
    · have : j = 0 := by omega
      simp [this]
  have hu := hlim.eventually_lt (paired SC.approx_exists (Nat.succ_pos j)).1 hhi
  filter_upwards [hl, hu, hs, eventually_gt_atTop (0:ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (c+1)),
    hlim.eventually_le_const (show c < c+1 by linarith)] with d hld hud hsd hd hdc hds
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have ht : s d < 1 := by nlinarith
  have hh : excess d (s d) < 2*j+1 := by
    rw [excess_lt_iff hd hsd ht, show 2*d+(2*j+1) = 2*d+2*(j+1)-1 by omega]
    exact lt_of_mul_lt_mul_left hud hp.le
  omega

theorem exact_jump :
    ∀ᶠ d : ℕ in atTop, excess d (1/((d:ℝ)+2)) =
      (if ∃ C D : Matrix (Fin (d+1)) (Fin (d+1)) ℝ, StochasticPair C D then 2 else 1) := by
  have hk : 1 < kappa 2 := by
    refine lt_of_lt_of_le ?_ (kappa_lower (by decide : 1 ≤ 2))
    rw [Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)]; norm_num
  filter_upwards [eventually_ge_atTop (10^6 : ℕ),
    eventually_odd SC.approx_exists (by decide : 1 ≤ 2) hk] with d hd hu
  have hd' : 0 < d := by omega
  have hs : 0 ≤ 1 / ((d:ℝ)+2) := by positivity
  have ht : 1 / ((d:ℝ)+2) < 1 := by
    rw [div_lt_one (by positivity : (0:ℝ) < d+2)]; linarith [Nat.cast_nonneg (α := ℝ) d]
  have h1 := (le_excess_iff hs ht).mpr (one_extra (d := d) (by omega))
  have h2 := (le_excess_iff hs ht).trans (SC.exact_iff hd)
  have h3 : excess d (1/((d:ℝ)+2)) < 3 := by
    rw [excess_lt_iff hd' hs ht, show 2*d+3 = 2*d+2*2-1 by omega]
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) d)
    refine lt_trans ?_ hu
    rw [← mul_div_assoc, div_lt_one (by positivity : (0:ℝ) < d+2)]
    linarith
  split
  next h => have := h2.mpr h; omega
  next h => have := mt h2.mp h; omega

end SC.Capacity
