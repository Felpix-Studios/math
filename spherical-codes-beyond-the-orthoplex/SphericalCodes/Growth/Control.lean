import SphericalCodes.Growth.Cutoff

/-!
# Controlling the defect and the excess

Use the same test parameter p in both cubic estimates. If L ≤ pH, use
the entrywise estimate. If L ≥ pH, use the spectral estimate. With this
choice the two linear bounds meet at L = pH. This avoids square roots
in the limiting argument and keeps the term in the excess.
-/

noncomputable section
namespace SC.Growth
open EndStatement

private lemma compare {D k L A H p E F : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (hL : 0 ≤ L) (hD : 4*L ≤ D)
    (hframe : 20*L + D + 6*k ≤ 48*A + F)
    (hlo : L ≤ p*H → 2*p*A ≤ 2*p^2*L + E)
    (hhi : p*H ≤ L → 2*p*A ≤ p^2*L + p^3*H + E) :
    p * (max (1-2*p) 0 * D + 6*k - 24*p*max (2*p-1) 0 * H) ≤ p*F + 24*E := by
  have h1 := mul_le_mul_of_nonneg_left hframe hp.le
  have h2 := mul_le_mul_of_nonneg_left hD hp.le
  rcases le_total (2*p) 1 with h | h
  · rw [max_eq_left (by linarith : 0 ≤ 1-2*p), max_eq_right (by linarith : 2*p-1 ≤ 0)]
    have h3 : 2*p*A ≤ 2*p^2*L + E := by
      rcases le_total L (p*H) with hh | hh
      · exact hlo hh
      · linarith only [hhi hh,mul_le_mul_of_nonneg_left hh (sq_nonneg p)]
    linarith only [h1, h3, mul_le_mul_of_nonneg_left hD (sq_nonneg p),
      mul_le_mul_of_nonneg_right h (mul_nonneg hp.le hL)]
  rw [max_eq_right (by linarith : 1-2*p ≤ 0), max_eq_left (by linarith : 0 ≤ 2*p-1)]
  rcases le_total L (p*H) with hh | hh
  · linarith only [h1,h2,hlo hh,mul_le_mul_of_nonneg_left hh
      (mul_nonneg hp.le (sub_nonneg.mpr h))]
  · linarith only [h1,h2,hhi hh,mul_le_mul_of_nonneg_left hh
      (mul_nonneg hp.le (sub_nonneg.mpr hp'))]

variable {d n m b k : ℕ} {s δ T C p z : ℝ} {x : Fin n → Space d}

private lemma uniform_center (P : Pairing x δ m b) (h : Code x s) (w : Window T s n)
    (hC : 0 < C) (hD : total x ≤ C*T^6) (hp : 0 < p) (hp' : p ≤ 1)
    (hs : s*T^6 ≤ p) (hns : n*s ≤ 2*p*T^2)
    (hd : 0 < δ) (hd' : δ ≤ 1/24) (hpd : 3*δ ≤ 2*p)
    (hz : δ*(3*(C+4096)+4) ≤ z) (ht : 24 ≤ z*T) :
    (mass P ≤ p*T^6 → 2*p*moment P ≤ 2*p^2*mass P + 2*z*T^6) ∧
    (p*T^6 ≤ mass P → 2*p*moment P ≤ p^2*mass P + p^3*T^6 + 2*z*T^6) := by
  have hpos := w.tpos
  have hs' := w.pos
  have h1 : 24*T^5 ≤ z*T^6 := by
    linarith only [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ T^5)]
  constructor
  · intro hl
    have hl' := hl.trans (mul_le_of_le_one_left (by positivity) hp')
    have h2 := entry_scale P h w hd (by linarith) hp hp' hl'
    have h3 : s * mass P ≤ p^2 := by
      linarith only [mul_le_mul_of_nonneg_left hl hs'.le, mul_le_mul_of_nonneg_left hs hp.le]
    have h4 : 4*δ ≤ z := by linarith only [hz, hd, mul_nonneg hd.le hC.le]
    linarith only [h2,h1, mul_le_mul_of_nonneg_right h3 (mass_nn P),
      mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ T^6),
      show 0 ≤ T^5 by positivity]
  · intro _
    have h2 := center_scale P h w hd (by linarith) hp hp' hpd
    have h3 : m*s ≤ p*T^2 := by
      have hc : 2*(m:ℝ)+b = n := by exact_mod_cast P.count
      linarith only [hns, congrArg (fun t => t*s) hc, mul_nonneg (Nat.cast_nonneg b) hs'.le]
    have h4 : moment P ≤ (C+4096)*T^6 := by
      linarith only [center_crude P h w hd hd', total_mass P h hd, hD,
        mass_nn P, show 0 ≤ T^6 by positivity]
    have h5 : 3*δ*moment P ≤ z*T^6 := by
      linarith only [mul_le_mul_of_nonneg_left h4 hd.le,
        mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ T^6),
        show 0 ≤ δ*T^6 by positivity]
    linarith only [h2,h5,h1,pow_le_pow_left₀ (by positivity) h3 3,
      pow_le_pow_right₀ w.one (by decide : 4 ≤ 5)]

/-- Uniform quantitative form of the last part of Section 9. -/
theorem control (γ ε : ℝ) (hg : 0 < γ) (he : 0 < ε) :
    ∃ T₀ : ℝ, ∀ {d k n : ℕ} {s T B p : ℝ} {x : Fin n → Space d},
      Window T s n → Code x s → 1 ≤ k → n = 2*d+k → T^8 = d → T₀ ≤ T →
      Below n k s B γ → 1/3 ≤ p → p ≤ 1 → s*T^6 ≤ p → n*s ≤ 2*p*T^2 →
      max (1-2*p) 0 * total x + 6*k ≤ (24*p*max (2*p-1) 0 + ε)*T^6 := by
  obtain ⟨C,T₁,hC,hbound⟩ := total_bound γ hg
  let z := ε/300
  have hz : 0 < z := by unfold z; positivity
  let δ₀ := min (1/24) (z/(3*(C+4096)+4))
  have hd₀ : 0 < δ₀ := by unfold δ₀; positivity
  have hd₁ : δ₀ ≤ 1/24 := min_le_left _ _
  obtain ⟨B₀,hB₀,hcut⟩ := choose_cutoff C hd₀ (by linarith) hz
  obtain ⟨N,hN⟩ := exists_nat_gt (B₀/z)
  have hN' : 0 < N := by exact_mod_cast (by positivity : 0 < B₀/z).trans hN
  refine ⟨max T₁ (max (24/z) (frameConstant B₀ N / z)), ?_⟩
  intro d k n s T B p x w h hk hn hT hlarge hB hp₀ hp' hs hns
  have hp : 0 < p := by linarith
  obtain ⟨ht₁,ht,ht'⟩ := (show T₁ ≤ T ∧ 24/z ≤ T ∧ frameConstant B₀ N / z ≤ T by
    simpa only [max_le_iff] using hlarge)
  have hD := hbound w h hk hn hT ht₁ hB
  obtain ⟨δ,m,b,⟨P⟩,hd,hd',hb,hb'⟩ := hcut w.tpos h w.tiny hD
  obtain ⟨hd₁,hd₃⟩ := (show δ ≤ 1/24 ∧ δ ≤ z/(3*(C+4096)+4) by
    simpa only [δ₀, le_min_iff] using hd')
  have hu := uniform_center P h w hC hD hp hp' hs hns hd hd₁ (by linarith)
    ((le_div_iff₀ (by positivity)).mp hd₃) (by linarith only [(div_le_iff₀ hz).mp ht])
  have hF : 20*mass P + total x + 6*k ≤ 48*moment P + 27*z*T^6 := by
    have hf := frame_scale P h w hn hk hd (by linarith) hB₀ hb' N hN'
    have ht₀ := w.tpos
    have h1 : 2*b/N ≤ 2*z*T^6 := by
      rw [div_le_iff₀ (by positivity : 0 < (N:ℝ))]
      linarith only [hb', mul_le_mul_of_nonneg_right ((div_lt_iff₀ hz).mp hN).le
        (by positivity : 0 ≤ T^6)]
    unfold total
    linarith only [hf,h1,hb,mul_le_mul_of_nonneg_right ((div_le_iff₀ hz).mp ht')
      (by positivity : 0 ≤ T^5)]
  have hfin := compare hp hp' (mass_nn P) (total_mass P h hd) hF hu.1 hu.2
  have h1 := mul_le_mul_of_nonneg_right hp' (by positivity : 0 ≤ z*T^6)
  apply le_of_mul_le_mul_left _ hp
  unfold z at hfin h1
  linarith only [hfin,h1,mul_le_mul_of_nonneg_right hp₀ (by positivity : 0 ≤ ε*T^6), show 0 ≤ ε*T^6 by positivity]

end SC.Growth
