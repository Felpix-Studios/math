import SphericalCodes.Spectral.FewScalars
import SphericalCodes.Growth.BlockRows

/-! # The number of unpaired labels below the transition ceiling -/

noncomputable section
namespace SC.Spectral
open Matrix Finset EndStatement
open scoped RealInnerProductSpace

namespace Few

private theorem scale_bounds {n s T δ γ C B : ℝ}
    (hs : 0 < s) (hs' : s*T^6 ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hT : 15/δ ≤ T) (hn : 0 ≤ n) (hn' : n ≤ 3*T^8)
    (hg : 0 < γ) (hC : 0 ≤ C) (hpsi : C^4+B^4 ≤ (1-γ)*n) :
    1 ≤ T ∧ 4*s ≤ δ ∧ C ≤ 2*T^2 := by
  have hTδ := (div_le_iff₀ hδ).mp hT
  have hT' : 1 ≤ T := by nlinarith [show 0 < T by exact lt_of_lt_of_le (by positivity) hT]
  have hp : 0 < T := by linarith
  have hpow : T ≤ T^6 := by simpa using pow_le_pow_right₀ hT' (by decide : 1 ≤ 6)
  refine ⟨hT', ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ hp
    linarith only [mul_le_mul_of_nonneg_left hpow hs.le, hs', hTδ]
  · apply (pow_le_pow_iff_left₀ hC (by positivity : 0 ≤ 2 * T^2) (by decide : (4:ℕ) ≠ 0)).mp
    linarith only [hn', hpsi, mul_nonneg hg.le hn, show 0 ≤ T^8 by positivity,
      show 0 ≤ B^4 by positivity]

private theorem compare {b T δ C γ M F q X A R : ℝ} (hg : 0 < γ)
    (hM : 2 < M) (hδ : 0 < δ) (hδ' : δ ≤ γ / (4 * (96 + 32 * M)))
    (hd1 : δ ≤ 1) (hT : 1 ≤ T) (hTδ : 15 / δ ≤ T) (hb : 0 ≤ b) (hC : 0 ≤ C) (hC' : C ≤ 2 * T^2)
    (hx : X ≤ b * δ + 15 * (b + T^6) / T) (hq : b - 5 * C^3 - 16 * X ≤ q)
    (ha : A ≤ (60 / δ) * C^3) (hlo : 2*q - b - A ≤ F)
    (hhi : F ≤ (1 + M) * (4*C^3 + b - q) + 1 + R)
    (hr : R ≤ 64*T^6 + (1-γ/2)*b) :
    b ≤ ((177 + 480 / δ + 88 * (1 + M)) / (γ/4)) * T^6 := by
  have hp : 0 < T := by linarith
  have h1 : 1 ≤ T^6 := one_le_pow₀ hT
  have h2 : C^3 ≤ 8 * T^6 := by linarith only [pow_le_pow_left₀ hC hC' 3]
  have h3 : 15 * (b + T^6) / T ≤ b * δ + T^6 := by
    rw [div_le_iff₀ hp]
    have h4 := (div_le_iff₀ hδ).mp hTδ
    have h5 : 15 ≤ T := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left h4 hb,
      mul_le_mul_of_nonneg_left h5 (show 0 ≤ T^6 by positivity)]
  have h4 : b - q ≤ 56 * T^6 + 32 * δ * b := by linarith only [hx,hq,h2,h3]
  have h5 : A ≤ (480/δ) * T^6 := by
    have h' := ha.trans (mul_le_mul_of_nonneg_left h2 (show 0 ≤ 60 / δ by positivity))
    refine h'.trans_eq ?_
    ring
  have h6 : (96+32*M)*δ*b ≤ γ/4*b := by
    have hh := (le_div_iff₀ (show 0 < 4 * (96+32*M) by linarith)).mp hδ'
    linarith only [mul_le_mul_of_nonneg_right hh hb]
  have h7 : 4 * C^3 + b - q ≤ 88 * T^6 + 32 * δ * b := by linarith only [h2,h4]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < γ / 4)]
  linarith only [hlo, hhi, hr, h1, h4, h5, h6,
    mul_le_mul_of_nonneg_left h7 (show 0 ≤ 1 + M by linarith)]

end Few

/-- The scale parameter is `T = d^(1/8)`. Only the bound on the two ends
of the spectrum depends on the distance `γ` from the transition. -/
theorem few (γ : ℝ) (hγ : 0 < γ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∃ C T₀ : ℝ, 0 < C ∧ ∀ {d k n m b : ℕ} {s T B : ℝ} {x : Fin n → Space d}
        (_P : Pairing x δ m b), Code x s → 1 ≤ k → n = 2*d+k → T^8 = d → T₀ ≤ T →
        0 < s → s*T^6 ≤ 1 → (n:ℝ) ≤ 3*T^8 → 0 ≤ B →
        (1+n*(s/(1-s)))^3 - 2*k ≤ B^3 →
        (1+n*(s/(1-s)))^4 + B^4 ≤ (1-γ) * n → (b:ℝ) ≤ C * T^6 := by
  obtain ⟨M,hM,htail⟩ := Few.choose_tail hγ
  have hM' : 0 < M := by linarith
  refine ⟨min 1 (γ/(4*(96+32*M))), by positivity, fun δ hδ hδ₀ =>
    ⟨(177 + 480/δ + 88*(1+M))/(γ/4), 15/δ, by positivity, ?_⟩⟩
  intro d k n m b s T B x P h hk hn hd hTδ hs hs' hn' hB hB' hpsi
  have hδ' := (le_min_iff.mp hδ₀).1
  have hT' : 1 ≤ T := by
    have ht : 15 ≤ T * δ := (div_le_iff₀ hδ).mp hTδ
    nlinarith [show 0 < T by exact lt_of_lt_of_le (by positivity) hTδ]
  have hs₀ : s < 1 := by
    have ht : 15 ≤ T * δ := (div_le_iff₀ hδ).mp hTδ
    have ht' : T ≤ T ^ 6 := by simpa using pow_le_pow_right₀ hT' (by decide : 1 ≤ 6)
    nlinarith
  let p := s / (1 - s)
  let C := 1 + n * p
  let w := 1 + b * p
  let U := (1 + γ / 8) * min C B
  let A := (C^3 - 2*k)/(1 - 3/M^2)
  have hp : 0 ≤ p := (div_pos hs (sub_pos.mpr hs₀)).le
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨hT,hδs,hC'⟩ := Few.scale_bounds hs hs' hδ hδ' hTδ hn₀.le hn' hγ hC hpsi
  have hU : 0 ≤ U := by unfold U; positivity
  have hA : A ≤ (1 + γ / 8) * min C B ^ 3 := htail C k B hC (by positivity) hB hB'
  have hAU : A ≤ U^3 := by
    unfold U
    rw [mul_pow]
    have hu' : 1 ≤ 1 + γ / 8 := by linarith
    exact hA.trans (mul_le_mul_of_nonneg_right
      (by simpa using pow_le_pow_right₀ hu' (by decide : 1 ≤ 3)) (by positivity))
  have hbn : (b : ℝ) ≤ n := by exact_mod_cast (show b ≤ n by have := P.count; omega)
  have hw : 1 ≤ w := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hp)
  have hw' : w ≤ C := add_le_add_right (mul_le_mul_of_nonneg_right hbn hp) _
  have hr : w^4 + min w U * A ≤ 64*T^6 + (1 - γ/2)*b :=
    Few.tail_total hw hw' hC' hn₀ (Nat.cast_nonneg b) hp rfl rfl hB hγ hpsi hA
  have hm : (m : ℝ) ≤ 2*T^8 := by
    have hmc : (2 : ℝ) * m + b = n := by exact_mod_cast P.count
    linarith only [hmc, hn', Nat.cast_nonneg (α := ℝ) b, show 0 ≤ T^8 by positivity]
  have hx := Growth.cross_le P h hs hδ hδ' hT hs' hm
  let G := gram ℝ x
  let f := fun j : Fin b => P.e (.inr j)
  have hf : Function.Injective f := P.e.injective.comp Sum.inr_injective
  let Q := (shift s G).submatrix f f
  have hsub : Q = shift s (gram ℝ P.Z) := shift_submatrix s G f hf
  have hq := Growth.block_rows P h hs (by linarith) hn
  rw [← hsub] at hq
  have hsmall (i j : Fin b) : shift s G (f i) (f j) ≤ 1 - δ/2 := by
    by_cases hij : i = j
    · subst j
      rw [shift_diag (G := G) hs₀ h.1]
      linarith
    rw [shift_offdiag s G (hf.ne hij), div_le_iff₀ (sub_pos.mpr hs₀)]
    have hfar : δ < 1 + G (f i) (f j) := (P.far i).trans_le (SC.defect_le _ _ _)
    nlinarith
  have hcard : Fintype.card (Fin n) = 2 * d + k := (Fintype.card_fin _).trans hn
  have ha := entry_fourth G s d k hs hs₀ (posSemidef_gram _ _) h.1 h.2
    (gram_rank_le _) hcard f hf δ hδ hδ' hsmall
  have hhi := block_fourth G s d k hs hs₀ (posSemidef_gram _ _) h.1 h.2
    (gram_rank_le _) hcard f hf M U hM hU (by rw [Fintype.card_fin]; exact hAU)
  have hQ : Q.IsHermitian := (shift_h s G (posSemidef_gram _ _)).submatrix f
  have hlo := collision_lower hQ (fun i j => shift_nonneg (G := G) hs₀ h.1 h.2 (f i) (f j))
  simp only [Fintype.card_fin] at ha hlo hhi
  refine Few.compare hγ hM hδ (le_min_iff.mp hδ₀).2 hδ' hT hTδ (Nat.cast_nonneg b)
    hC hC' hx hq ha hlo ?_ hr
  rw [← add_assoc _ (w ^ 4)]
  exact hhi

end SC.Spectral
