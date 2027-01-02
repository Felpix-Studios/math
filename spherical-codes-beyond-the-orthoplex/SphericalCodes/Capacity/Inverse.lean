import SphericalCodes.Capacity.Basic
import SphericalCodes.Growth.Lower
import SphericalCodes.Spectral.Antipodal
import SphericalCodes.Affine.Scales

/-! # Inversion below the transition

For the lower bound, round down a slightly smaller target and apply the
opposite-pair construction. The uniform lower bound on the signed optimum
can be applied directly at the capacity for the reverse inequality.
-/

noncomputable section
namespace SC.Capacity
open Filter EndStatement Asymptotics Real
open SC.Affine (scale scale_top scale_pos scale_eq PrimeSupply)

theorem scale_identity (d : ℕ) : scale d ^ 2 * √(d:ℝ) = (d:ℝ)^2 := by
  rw [scale_eq, mul_pow, sq_sqrt (sqrt_nonneg _), mul_assoc, mul_self_sqrt (Nat.cast_nonneg _),
    sq_sqrt (Nat.cast_nonneg _), sq]

private theorem scaled_le {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (hb : scale d * s ≤ 1) :
    ((d:ℝ)*s)^2 ≤ √(d:ℝ) := by
  rw [mul_pow, ← scale_identity]
  have h : 0 ≤ scale d := by unfold scale; positivity
  linarith only [mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg h hs) hb 2) (sqrt_nonneg (d:ℝ))]

private theorem eventual_domain (s : ℕ → ℝ)
    (hs : Tendsto (fun d : ℕ => (d:ℝ)*s d) atTop atTop)
    (hb : ∀ᶠ d : ℕ in atTop, scale d * s d ≤ 1) :
    ∀ᶠ d : ℕ in atTop, 0 < d ∧ 0 < s d ∧ s d < 1 := by
  filter_upwards [eventually_gt_atTop 0, hs.eventually (eventually_gt_atTop 0),
    scale_top.eventually (eventually_gt_atTop 1), hb] with d hd h h1 h2
  refine ⟨hd, pos_of_mul_pos_right h (Nat.cast_nonneg _), ?_⟩
  exact lt_of_mul_lt_mul_left (by rw [mul_one]; exact h2.trans_lt h1) (scale_pos hd).le

private theorem rounded_small (s : ℕ → ℝ) (a : ℝ) (ha : 0 < a)
    (hs : Tendsto (fun d : ℕ => (d:ℝ)*s d) atTop atTop)
    (hb : ∀ᶠ d : ℕ in atTop, scale d * s d ≤ 1) :
    (fun d : ℕ => (⌊a * ((d:ℝ)*s d)^2⌋₊ : ℝ)) =o[atTop] (fun d : ℕ => (d:ℝ)) := by
  apply IsLittleO.of_bound
  intro c hc
  filter_upwards [eventual_domain s hs hb, hb,
    SC.Affine.root_tendsto.eventually (eventually_ge_atTop (a/c))] with d hd h hroot
  simp only [Real.norm_eq_abs, Nat.abs_cast]
  refine (Nat.floor_le (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (scaled_le hd.2.1.le h) ha.le).trans ?_
  have ha' := (div_le_iff₀ hc).mp hroot
  linarith only [mul_le_mul_of_nonneg_right ha' (sqrt_nonneg (d:ℝ)),
    congrArg (c * ·) (sq_sqrt (Nat.cast_nonneg (α := ℝ) d))]

theorem inverse_lower (prime_supply : PrimeSupply) (s : ℕ → ℝ)
    (hs : Tendsto (fun d : ℕ => (d:ℝ)*s d) atTop atTop)
    (hb : ∀ᶠ d : ℕ in atTop, scale d * s d ≤ 1)
    (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1/4) :
    ∀ᶠ d : ℕ in atTop, (1-3*ε) * (2*((d:ℝ)*s d)^2) ≤ (excess d (s d) : ℝ) := by
  let a := 2*(1-ε)^2
  have ha : 0 < a := mul_pos (by norm_num) (sq_pos_of_pos (by linarith))
  let k (d : ℕ) := ⌊a * ((d:ℝ)*s d)^2⌋₊
  have h2 : Tendsto (fun d : ℕ => ((d:ℝ)*s d)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hs
  have hk : Tendsto k atTop atTop := tendsto_nat_floor_atTop.comp (h2.const_mul_atTop ha)
  have hu := SC.Spectral.antipodal prime_supply k hk (rounded_small s a ha hs hb) ε he
  filter_upwards [eventual_domain s hs hb, hu, h2.eventually (eventually_ge_atTop (1/ε))]
    with d hd h hD
  have hp : (0:ℝ) < d := by exact_mod_cast hd.1
  have hs' := hd.2.1
  have hl : √((k d:ℝ)/2) ≤ (1-ε)*((d:ℝ)*s d) := by
    rw [Real.sqrt_le_iff]
    refine ⟨mul_nonneg (by linarith) (mul_pos hp hs').le, ?_⟩
    have hle : (k d:ℝ) ≤ a * ((d:ℝ)*s d)^2 := Nat.floor_le (by positivity)
    unfold a at hle
    linarith only [hle]
  have hfeas : k d ≤ excess d (s d) := by
    rw [le_excess_iff_rho hd.1 hs'.le hd.2.2]
    refine h.trans ?_
    rw [← mul_div_assoc, div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ 1+ε by positivity),
      mul_nonneg (sq_nonneg ε) (mul_pos hp hs').le]
  have hf : a * ((d:ℝ)*s d)^2 < (k d:ℝ)+1 := Nat.lt_floor_add_one _
  have hle : (k d : ℝ) ≤ excess d (s d) := by exact_mod_cast hfeas
  unfold a at hf
  linarith only [hf, hle, (div_le_iff₀ he).mp hD, sq_nonneg (ε*((d:ℝ)*s d))]

private theorem inverse_upper (s : ℕ → ℝ)
    (hs : Tendsto (fun d : ℕ => (d:ℝ)*s d) atTop atTop)
    (β : ℝ) (hb : β < 1/2) (hlim : ∀ᶠ d : ℕ in atTop, scale d * s d ≤ β)
    (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1/4) (he'' : ε ≤ 1/2-β) :
    ∀ᶠ d : ℕ in atTop, (excess d (s d):ℝ) ≤ (1+5*ε) * (2*((d:ℝ)*s d)^2) := by
  have hb' := hlim.mono (fun _ h => h.trans (by linarith : β ≤ 1))
  filter_upwards [eventual_domain s hs hb', Growth.lower_uniform ε he, hlim]
    with d hd h hβ
  let k := excess d (s d)
  by_cases hk : 0 < k
  · have hp : (0:ℝ) < d := by exact_mod_cast hd.1
    have hs' := hd.2.1
    have hρ : ρ d (2*d+k) ≤ s d := (le_excess_iff_rho hd.1 hs'.le hd.2.2).mp le_rfl
    have hl := (h k hk).trans hρ
    rw [mul_min_of_nonneg _ _ (by linarith : 0 ≤ 1-ε), min_le_iff] at hl
    have h1 : (1-ε) * (√(↑((k+1)/2:ℕ):ℝ) / d) ≤ s d := by
      refine hl.resolve_right (not_le.mpr ?_)
      change s d < (1-ε) * (1/(2*scale d))
      rw [← mul_div_assoc, lt_div_iff₀ (mul_pos (by norm_num) (scale_pos hd.1))]
      linarith only [he'',hβ,hb]
    rw [← mul_div_assoc, div_le_iff₀ hp] at h1
    have h2 : √(↑((k+1)/2:ℕ):ℝ) ≤ (1+2*ε) * (d*s d) := by
      have hx : 1 ≤ (1+2*ε)*(1-ε) := by nlinarith
      linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1+2*ε by positivity),
        mul_le_mul_of_nonneg_right hx (sqrt_nonneg (↑((k+1)/2:ℕ):ℝ))]
    have h3 := (Real.sqrt_le_iff.mp h2).2
    have h4 : (k:ℝ) ≤ 2*(↑((k+1)/2:ℕ):ℝ) := by
      exact_mod_cast (show k ≤ 2*((k+1)/2) by omega)
    change (k:ℝ) ≤ _
    linarith only [h3, h4, mul_le_mul_of_nonneg_right
      (show (1+2*ε)^2 ≤ 1+5*ε by nlinarith) (sq_nonneg ((d:ℝ)*s d))]
  · rw [show excess d (s d) = 0 from Nat.eq_zero_of_not_pos hk, Nat.cast_zero]
    positivity

theorem inverse_slow (prime_supply : PrimeSupply) (s : ℕ → ℝ)
    (hs : Tendsto (fun d : ℕ => (d:ℝ)*s d) atTop atTop)
    (hlim : ∃ β : ℝ, β < 1/2 ∧ ∀ᶠ d : ℕ in atTop, (d:ℝ)^((3:ℝ)/4) * s d ≤ β) :
    (fun d : ℕ => (excess d (s d) : ℝ)) ~[atTop]
      fun d : ℕ => 2*((d:ℝ)*s d)^2 := by
  obtain ⟨β,hb,hlim⟩ := hlim
  apply IsLittleO.of_bound
  intro c hc
  let ε := min (min (1/4) (1/2-β)) (c/5)
  have he : 0 < ε := by
    unfold ε
    exact lt_min (lt_min (by norm_num) (by linarith)) (by positivity)
  have h1 : ε ≤ 1/4 := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : ε ≤ 1/2-β := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : ε ≤ c/5 := min_le_right _ _
  have hb' := hlim.mono fun _ h => h.trans (by linarith : β ≤ 1)
  filter_upwards [inverse_lower prime_supply s hs hb' ε he h1,
    inverse_upper s hs β hb hlim ε he h1 h2] with d hlo hhi
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (show 0 ≤ 2*((d:ℝ)*s d)^2 by positivity), abs_le]
  constructor <;> linarith only [hlo, hhi,
    mul_le_mul_of_nonneg_right h3 (sq_nonneg ((d:ℝ)*s d)),
    mul_nonneg he.le (sq_nonneg ((d:ℝ)*s d))]

end SC.Capacity
