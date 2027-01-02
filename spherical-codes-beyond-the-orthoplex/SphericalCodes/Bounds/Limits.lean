import SphericalCodes.Affine.Orders
import SphericalCodes.Spectral.Complement
import SphericalCodes.Fixed.Strict
import SphericalCodes.Pairing.Approx

/-!
# Paired limits and the size of the constants

A finite-dimensional compression suffices for the two limits. To
estimate the constants, fix the field order first and let the ambient
dimension tend to infinity, using all slope classes in the frame.
-/

noncomputable section
namespace SC
open EndStatement Filter Asymptotics Fixed
open scoped Topology

theorem common_limits {h : ℕ} (hh : 1 ≤ h) :
    Tendsto (fun d : ℕ => (d:ℝ) * ρ d (2*d+2*h-1)) atTop (𝓝 (kappa h)) ∧
    Tendsto (fun d : ℕ => (d:ℝ) * ρ d (2*d+2*h)) atTop (𝓝 (kappa h)) :=
  paired approx_exists hh

theorem kappa_prime {h p : ℕ} (hh : 1 ≤ h) (hp : p.Prime)
    (hm : p % 4 = 3) (hle : h ≤ p^2) : kappa h ≤ p+1 := by
  let N : ℕ := 2 * (p * (p * (p+1)))
  have hi := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (N:ℝ)
  have ht := (tendsto_const_nhds (x := (p:ℝ)+1)).div (hi.const_sub 1) (by norm_num)
  rw [sub_zero,div_one] at ht
  refine le_of_tendsto_of_tendsto (common_limits hh).2 ht ?_
  filter_upwards [eventually_gt_atTop N] with d hd
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hd' : (N:ℝ) < d := by exact_mod_cast hd
  have hd₀ : 0 < (d:ℝ) := lt_of_le_of_lt (by positivity) hd'
  have hb := Spectral.Frame.upper hp hm hp.pos le_rfl
    (by omega : 2*h ≤ 2*p^2) hd
  refine (mul_le_mul_of_nonneg_left hb hd₀.le).trans_eq ?_
  change (d:ℝ) * _ = ((p:ℝ)+1)/(1-(N:ℝ)/d)
  have hn : (N:ℝ) = 2 * ((p:ℝ) * (p * (p+1))) := by simp [N]
  have hl : (p:ℝ) * (p+1) - p = p^2 := by ring
  rw [← hn, hl, show (1-(N:ℝ)/d) = ((d:ℝ)-N)/d by rw [sub_div,div_self hd₀.ne']]
  field_simp [(sub_pos.mpr hd').ne']

lemma kappa_equiv (pr : Affine.PrimeSupply) : kappa ~[atTop] fun h : ℕ => Real.sqrt h := by
  have ht := Affine.root_tendsto
  apply (isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with h hh
    exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hh)).ne')).mpr
  apply tendsto_order.mpr
  constructor
  · intro r hr
    filter_upwards [eventually_ge_atTop 1] with h hh
    exact hr.trans_le ((one_le_div (Real.sqrt_pos.mpr (by exact_mod_cast hh))).mpr
      (kappa_lower hh))
  · intro r hr
    let ε := (r-1)/2
    have he : 0 < ε := by unfold ε; linarith
    filter_upwards [eventually_ge_atTop 1, ht.eventually (pr ε he),
      ht.eventually (eventually_gt_atTop (1/ε))] with h hh hpr hlarge
    obtain ⟨p,hp,hm,hl,hu⟩ := hpr
    have hle : h ≤ p^2 := by exact_mod_cast (Real.sqrt_le_iff.mp hl).2
    have hK := kappa_prime hh hp hm hle
    have hh' : 0 < Real.sqrt h := Real.sqrt_pos.mpr (by exact_mod_cast hh)
    rw [Pi.div_apply, div_lt_iff₀ hh']
    have hh'' := (div_lt_iff₀ he).mp hlarge
    change (p:ℝ) ≤ (1+ε)*Real.sqrt h at hu
    change 1 < Real.sqrt h * ε at hh''
    unfold ε at hu hh''
    linarith only [hK,hu,hh'']

theorem paired_limits (pr : Affine.PrimeSupply) : PairedLimits :=
  ⟨kappa, kappa_one, fun _ hh => kappa_strict hh, kappa_equiv pr, fun _ hh => common_limits hh⟩

end SC
