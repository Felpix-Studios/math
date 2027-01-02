import SphericalCodes.Spectral.Complement

/-! # The upper bound from opposite pairs

Fix the number of slope classes after choosing an error tolerance. The
hypothesis `k = o(d)` then absorbs the rounding cost of the finite table.
-/

noncomputable section
namespace SC.Spectral
open Filter Asymptotics EndStatement

private theorem scalar_upper {d p ℓ k t η : ℝ}
    (hd : 0 < d) (ht : 0 ≤ t) (he : t^2 = k / 2)
    (hη : 0 < η) (hη' : η ≤ 1) (hl : 0 < ℓ) (hl' : (1+η)/η ≤ ℓ)
    (hp : 1 ≤ p) (hp' : p ≤ (1+η)*t) (hk : k ≤ η / (8 * ℓ * (1+η)) * d) :
    2 * (ℓ * (p * (p+1))) < d ∧
      (ℓ * (p * (p+1)) / (ℓ * (p+1) - p)) / (d - 2 * (ℓ * (p * (p+1)))) ≤
        (1 + η)^3 * (t/d) := by
  let N := ℓ * (p * (p+1))
  let R := ℓ * (p+1) - p
  have hp0 : 0 < p := by linarith
  have hL := (div_le_iff₀ hη).mp hl'
  have hL' : 1 ≤ ℓ := by nlinarith
  have hr : 0 < R := by unfold R; nlinarith
  have h1 : N / R ≤ (1+η)*p := by
    rw [div_le_iff₀ hr]
    unfold N R
    linarith only [mul_le_mul_of_nonneg_right hL (sq_nonneg p),
      show 0 ≤ η * ℓ * p by positivity]
  have h2 : N / R ≤ (1+η)^2 * t := by
    linarith only [h1, mul_le_mul_of_nonneg_left hp' (show 0 ≤ 1+η by positivity)]
  have h3 : N ≤ 4 * ℓ * k := by
    have hp2 : p ≤ 2*t := by nlinarith
    have hh : p*(p+1) ≤ 4*k := by nlinarith
    unfold N
    linarith only [mul_le_mul_of_nonneg_left hh hl.le]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 8 * ℓ * (1+η))] at hk
  have h4 : d ≤ (1+η)*(d-2*N) := by
    linarith only [hk, mul_le_mul_of_nonneg_right h3 (show 0 ≤ 1+η by positivity)]
  have h5 : 0 < d-2*N := pos_of_mul_pos_right (hd.trans_le h4) (by positivity)
  refine ⟨by exact sub_pos.mp h5, ?_⟩
  change (N/R) / (d-2*N) ≤ _
  rw [div_le_iff₀ h5, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_right h2 hd.le,
    mul_le_mul_of_nonneg_left h4 (show 0 ≤ (1+η)^2 * t by positivity)]

/-- Upper branch from a prime in each sufficiently large relative interval.
The factor of two in the square root comes from taking both signs. -/
theorem antipodal_absolute
    (prime_supply : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ x ≤ (p:ℝ) ∧ (p:ℝ) ≤ (1 + ε)*x)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (ho : (fun d => (k d : ℝ)) =o[atTop] (fun d : ℕ => (d : ℝ))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop,
      Directions d (d+(k d+1)/2) ((1+ε) * (Real.sqrt ((k d : ℝ)/2) / d)) := by
  intro ε hε
  let η := min 1 (ε / 7)
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1 := min_le_left _ _
  have he : (1+η)^3 ≤ 1+ε := by
    have hh : η ≤ ε/7 := min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_left hη' (sq_nonneg η)]
  obtain ⟨ℓ,hℓ⟩ := exists_nat_ge ((1+η)/η)
  have hℓ' : 0 < (ℓ:ℝ) := lt_of_lt_of_le (by positivity) hℓ
  have ht : Tendsto (fun d => Real.sqrt ((k d : ℝ)/2)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop.comp hk).atTop_div_const
      (by norm_num : (0:ℝ) < 2))
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop (ℓ:ℝ)),
    ht.eventually (prime_supply η hη), ho.bound (show 0 < η / (8 * ℓ * (1+η)) by positivity)]
    with d hd hdℓ hex hkd
  obtain ⟨p,hp,hmod,hl,hu⟩ := hex
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hℓp : ℓ ≤ p := by exact_mod_cast hdℓ.trans hl
  have hk' : k d ≤ 2*p^2 := by
    have hle := (Real.sqrt_le_iff.mp hl).2
    exact_mod_cast (show (k d : ℝ) ≤ 2*(p:ℝ)^2 by linarith)
  simp only [Real.norm_eq_abs, Nat.abs_cast] at hkd
  obtain ⟨hsize,hbound⟩ := scalar_upper hd' (Real.sqrt_nonneg _)
    (Real.sq_sqrt (by positivity)) hη hη' hℓ' hℓ
    (show (1:ℝ) ≤ p by exact_mod_cast hp.pos) hu hkd
  refine (Frame.upper_absolute hp hmod (by exact_mod_cast hℓ') hℓp hk' ?_).mono le_rfl
    (hbound.trans (mul_le_mul_of_nonneg_right he (by positivity)))
  exact_mod_cast hsize

theorem antipodal
    (prime_supply : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ x ≤ (p:ℝ) ∧ (p:ℝ) ≤ (1 + ε)*x)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (ho : (fun d => (k d : ℝ)) =o[atTop] (fun d : ℕ => (d : ℝ))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop,
      ρ d (2*d+k d) ≤ (1+ε) * (Real.sqrt ((k d : ℝ)/2) / d) := by
  intro ε he
  filter_upwards [eventually_ge_atTop 2,antipodal_absolute prime_supply k hk ho ε he]
    with d hd h
  exact h.rho hd

end SC.Spectral
