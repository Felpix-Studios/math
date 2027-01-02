import SphericalCodes.Growth.Control

/-!
# Pairing below the transition ceiling

The normalized ends of the spectrum are u = Λ/T² and v = B/T².
The comparison of tangents at one is polynomial. We keep the estimate
uniform to obtain a bound for all codes beyond a fixed dimension.
-/

noncomputable section
namespace SC.Growth
open EndStatement Finset Matrix Spectral

variable {d n k : ℕ} {s T B γ : ℝ} {x : Fin n → Space d}

theorem cube_budget (h : Code x s) (hs : 0 < s) (hs' : s < 1) (hn : n = 2*d+k) :
    2*k ≤ (1 + n * (s/(1-s)))^3 := by
  have h0 := shift_cube hs hs' (posSemidef_gram ℝ x) h.1 h.2 (gram_rank_le x)
    (by simpa using hn : Fintype.card (Fin n) = 2*d+k)
  rw [Fintype.card_fin] at h0
  exact (le_add_of_nonneg_left (sum_nonneg fun i _ => lowerCube_nn _)).trans h0

lemma total_nn (h : Code x s) : 0 ≤ total x := sum_nonneg fun i _ => SC.defect_nonneg h i

private lemma normalized (h : Code x s) (hs : 0 < s) (hs' : s < 1)
    (hg : 0 < γ) (hg' : γ ≤ 1) (hB : Below n k s B γ) (hn : n = 2*d+k)
    (hT : T^8 = d) (ht : 2 ≤ T) (ht' : 2/γ ≤ T) :
    Window T s n ∧ k ≤ 2*T^6 ∧ ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 3/2 ∧
      s*T^6 ≤ u/2 ∧ n*s ≤ u*T^2 ∧ u^4 + v^4 ≤ 2-γ ∧ (u^3-v^3)*T^6 ≤ 2*k := by
  let L := 1 + n * (s/(1-s))
  have hp : 0 < T := by linarith
  have hq : 0 < s / (1-s) := div_pos hs (sub_pos.mpr hs')
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hL' : 0 ≤ L := by linarith
  have h4 : L^4 + B^4 ≤ (1-γ)*n := hB.fourth
  have h3 : 2*k ≤ L^3 := cube_budget h hs hs' hn
  have hn' : (n:ℝ) = 2*T^8 + k := by rw [hT]; exact_mod_cast hn
  have hL4 : L^4 ≤ 4*T^8 := by
    linarith only [hn', h3, h4, mul_nonneg hg.le (Nat.cast_nonneg (α := ℝ) n),
      pow_le_pow_right₀ hL (by decide : 3 ≤ 4), show 0 ≤ B^4 by positivity]
  have hLs : L ≤ 3/2*T^2 := by
    apply (pow_le_pow_iff_left₀ hL' (by positivity : 0 ≤ 3/2*T^2) (by decide : (4:ℕ) ≠ 0)).mp
    linarith only [hL4, show 0 ≤ T^8 by positivity]
  have hk : (k:ℝ) ≤ 2*T^6 := by
    linarith only [h3,pow_le_pow_left₀ hL' hLs 3,show 0 ≤ T^6 by positivity]
  have h6 : 2*T^6 ≤ γ*T^8 := by
    have h7 : 2 ≤ γ*T^2 := by
      linarith only [(div_le_iff₀ hg).mp ht',mul_le_mul_of_nonneg_left
        (by nlinarith : T ≤ T^2) hg.le]
    linarith only [mul_le_mul_of_nonneg_right h7 (by positivity : 0 ≤ T^6)]
  have hsize : (n:ℝ) ≤ (2+γ)*T^8 := by linarith only [hn',hk,h6]
  have hns : n*s ≤ L := by
    have hd := le_div_self hs.le (sub_pos.mpr hs') (by linarith)
    unfold L
    linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) n)]
  let u := L/T^2
  let v := B/T^2
  have hu : u*T^2 = L := div_mul_cancel₀ _ (by positivity)
  have hv : v*T^2 = B := div_mul_cancel₀ _ (by positivity)
  have hu' : u ≤ 3/2 := (div_le_iff₀ (by positivity : 0 < T^2)).mpr hLs
  have hsT : s*T^6 ≤ u/2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < T^2)
    linarith only [hu,hns,mul_le_mul_of_nonneg_right
      (by linarith only [hn', Nat.cast_nonneg (α := ℝ) k] : 2*T^8 ≤ (n:ℝ)) hs.le]
  have hw : Window T s n := ⟨ht,hs,by linarith only [hsT,hu'],by
    linarith only [hsize,mul_le_mul_of_nonneg_right hg' (by positivity : 0 ≤ T^8)]⟩
  refine ⟨hw,hk,u,v,div_nonneg hL' (sq_nonneg _),hu',hsT,hns.trans_eq hu.symm,?_,?_⟩
  · apply le_of_mul_le_mul_right _ (by positivity : 0 < T^8)
    rw [← hu, ← hv] at h4
    linarith only [h4, mul_le_mul_of_nonneg_left hsize (sub_nonneg.mpr hg'),
      show 0 ≤ γ^2*T^8 by positivity]
  · have hc : L^3 - 2*k ≤ B^3 := hB.cube
    rw [← hu, ← hv] at hc
    linarith only [hc]

private lemma tangent {u v : ℝ} (hu : 0 ≤ u) (h4 : u^4+v^4 ≤ 2-γ) :
    24*(u-1) + 3*γ ≤ 4*(u^3-v^3) := by
  have h1 := mul_nonneg (sq_nonneg (u-1)) (show 0 ≤ u+2 by positivity)
  have h2 := mul_nonneg (sq_nonneg (u-1)) (show 0 ≤ u^2+2*u+3 by positivity)
  have h3 := mul_nonneg (sq_nonneg (v-1)) (show 0 ≤ 3*v^2+2*v+1 by nlinarith [sq_nonneg (v+1)])
  linarith only [h1,h2,h3,h4]

private lemma force_gap {u v D k H z : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 3/2)
    (h4 : u^4+v^4 ≤ 2-γ) (h3 : (u^3-v^3)*H ≤ 2*k)
    (hg : 0 < γ) (hg' : γ ≤ 1) (hH : 0 < H) (hk : 0 ≤ k) (hD : 0 ≤ D)
    (hz : z ≤ γ/4)
    (h : let p := max (1/3) (u/2)
         max (1-2*p) 0 * D + 6*k ≤ (24*p*max (2*p-1) 0 + z)*H) :
    γ/12 * D ≤ z*H := by
  have h1 := mul_le_mul_of_nonneg_right (tangent hu h4) hH.le
  have h2 : u ≤ 1-γ/12 := by
    by_contra! hbad
    have hup : 1/3 ≤ u/2 := by linarith
    dsimp only at h
    rw [max_eq_right hup] at h
    have hn := mul_nonneg (le_max_right (1-2*(u/2)) 0) hD
    rcases le_total u 1 with hle | hge
    · rw [max_eq_right (by linarith : 2*(u/2)-1 ≤ 0)] at h
      linarith only [h, h1, h3, hn, mul_lt_mul_of_pos_right hbad hH,
        mul_le_mul_of_nonneg_right hz hH.le, mul_pos hg hH]
    · rw [max_eq_left (by linarith : 0 ≤ 2*(u/2)-1)] at h
      linarith only [h,h1,h3,hn,mul_le_mul_of_nonneg_right hu'
        (mul_nonneg (sub_nonneg.mpr hge) hH.le),mul_le_mul_of_nonneg_right hz hH.le,mul_pos hg hH]
  have hgap : γ/12 ≤ 1-2*max (1/3) (u/2) := by
    rcases le_total (1/3) (u/2) with hle | hge
    · rw [max_eq_right hle]; linarith
    · rw [max_eq_left hge]; linarith
  dsimp only at h
  rw [max_eq_right (by linarith : 2*max (1/3) (u/2)-1 ≤ 0)] at h
  linarith only [h,hk,mul_le_mul_of_nonneg_right (hgap.trans (le_max_left _ 0)) hD]

/-- Theorem 8.1 in uniform ε form. This also gives k = O(d^(3/4)). -/
theorem pairing (γ ε : ℝ) (hg : 0 < γ) (hg' : γ ≤ 1) (he : 0 < ε) :
    ∃ T₀ : ℝ, ∀ {d k n : ℕ} {s T B : ℝ} {x : Fin n → Space d},
      Code x s → 0 < s → s < 1 → 1 ≤ k → n = 2*d+k → T^8 = d → T₀ ≤ T →
      Below n k s B γ → Window T s n ∧ k ≤ 2*T^6 ∧ total x ≤ ε*T^6 := by
  let z := min (γ/4) (ε*γ/12)
  have hz : 0 < z := by unfold z; positivity
  obtain ⟨T₁,h₁⟩ := control γ z hg hz
  refine ⟨max T₁ (max 2 (2/γ)), ?_⟩
  intro d k n s T B x h hs hs' hk hn hT ht hB
  simp only [max_le_iff] at ht
  obtain ⟨w,hk',u,v,hu,hu',hsT,hns,h4,h3⟩ :=
    normalized h hs hs' hg hg' hB hn hT ht.2.1 ht.2.2
  let p := max (1/3) (u/2)
  have hp : u/2 ≤ p := le_max_right _ _
  have hp' : p ≤ 1 := max_le (by norm_num) (by linarith)
  have hns' : n*s ≤ 2*p*T^2 := by
    linarith only [hns, mul_le_mul_of_nonneg_right hp (sq_nonneg T)]
  have hctrl := h₁ w h hk hn hT ht.1 hB (le_max_left _ _) hp' (hsT.trans hp) hns'
  have ht' := w.tpos
  have hgap := force_gap hu hu' h4 h3 hg hg' (by positivity) (Nat.cast_nonneg _)
    (total_nn h) (min_le_left _ _) hctrl
  refine ⟨w,hk',?_⟩
  apply le_of_mul_le_mul_left _ hg
  have hz' : z ≤ ε*γ/12 := min_le_right _ _
  linarith only [hgap,mul_le_mul_of_nonneg_right hz' (by positivity : 0 ≤ T^6)]

end SC.Growth
