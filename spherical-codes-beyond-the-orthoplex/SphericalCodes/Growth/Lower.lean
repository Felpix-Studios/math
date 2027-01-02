import SphericalCodes.Growth.FiniteLower

/-! # The lower bound for arbitrary excess -/

noncomputable section
namespace SC.Growth
open EndStatement Filter Real Topology

/-- T satisfies T⁸ = d and T⁶ = d^(3/4). -/
def scale (d : ℕ) := (d:ℝ)^((1:ℝ)/8)

lemma scale_top : Tendsto scale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp tendsto_natCast_atTop_atTop

lemma scale_eight (d : ℕ) : scale d ^ 8 = d := by
  unfold scale
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma scale_six (d : ℕ) : scale d ^ 6 = (d:ℝ)^((3:ℝ)/4) := by
  unfold scale
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma scale_pos {d : ℕ} (hd : 0 < d) : 0 < scale d := by unfold scale; positivity

/-- The normalized fourth moment budget. -/
def psi (n k : ℕ) (s : ℝ) :=
  let L := 1 + n*(s/(1-s))
  (L^4 + (L^3-2*k)^((4:ℝ)/3)) / n

theorem below_of_psi {d n k : ℕ} {s γ : ℝ} {x : Fin n → Space d}
    (h : Code x s) (hs : 0 < s) (hs' : s < 1) (hn : n = 2*d+k)
    (hn' : 0 < n) (hp : psi n k s ≤ 1-γ) :
    ∃ B, Below n k s B γ := by
  let L := 1 + n*(s/(1-s))
  have h0 : 0 ≤ L^3-2*k := sub_nonneg.mpr (cube_budget h hs hs' hn)
  refine ⟨(L^3-2*k)^((1:ℝ)/3), Real.rpow_nonneg h0 _, ?_, ?_⟩
  · rw [← Real.rpow_mul_natCast h0]
    norm_num
    exact le_rfl
  · rw [← Real.rpow_mul_natCast h0, show (1:ℝ)/3 * (4:ℕ) = 4/3 by norm_num]
    exact (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mp hp

lemma half_pos {k : ℕ} (hk : 0 < k) : 0 < (↑((k+1)/2 : ℕ) : ℝ) := by
  exact_mod_cast (show 0 < (k+1)/2 by omega)

/-- The liminf alternative of Corollary 10.3 in eventual form. It
also applies if the maximum tends to positive infinity. -/
theorem alternative (k : ℕ → ℕ) (s : ℕ → ℝ) (hk : ∀ᶠ d in atTop, 0 < k d)
    (h : ∀ᶠ d in atTop, 0 < s d ∧ s d < 1 ∧ Feasible d (2*d+k d) (s d))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, 1-ε ≤ max (d*s d / √(↑((k d+1)/2 : ℕ) : ℝ))
      (psi (2*d+k d) (k d) (s d)) := by
  let γ := min ε 1
  have hg : 0 < γ := by unfold γ; positivity
  obtain ⟨T₀,hrt⟩ := rank_below γ ε hg (min_le_right _ _) he
  filter_upwards [hk,h,scale_top.eventually (eventually_ge_atTop T₀)] with d hkd hh ht
  obtain ⟨hs,hs',x,hx⟩ := hh
  rcases le_total (1-ε) (psi (2*d+k d) (k d) (s d)) with hhi|hlo
  · exact le_max_of_le_right hhi
  have hγ : γ ≤ ε := min_le_left _ _
  obtain ⟨B,hB⟩ := below_of_psi hx hs hs' rfl (by omega) (hlo.trans (sub_le_sub_left hγ _))
  apply le_max_of_le_left
  rw [le_div_iff₀ (sqrt_pos.mpr (half_pos hkd))]
  exact hrt hx hs hs' hkd rfl (scale_eight d) ht hB

variable {d n k : ℕ} {T s η : ℝ}

private lemma small_ceiling (hη : 0 < η) (hη' : η ≤ 1/2)
    (hT : 2 ≤ T) (ht : 6/η ≤ T) (hd : T^8 = d) (hn : n = 2*d+k)
    (hk : k ≤ 2*T^4) (hs : 0 < s) (hs' : s ≤ (1-η)*(1/(2*T^6))) :
    s < 1 ∧ Below n k s (1 + n*(s/(1-s))) (η/2) := by
  have ht' : 0 < T := by linarith
  have h1 : 1 ≤ T := by linarith
  have h2 : 2*s*T^6 ≤ 1-η := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)] at hs'
    linarith only [hs']
  have h3 : s*T^2 ≤ 1 := by
    linarith only [h2,hη,mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h1 (by decide : 2 ≤ 6)) hs.le]
  have h4 : s < 1 := by
    linarith only [h2,hη,mul_le_mul_of_nonneg_left (one_le_pow₀ h1 (n:=6)) hs.le]
  have h5 : (n:ℝ) = 2*T^8+k := by rw [hd]; exact_mod_cast hn
  have h6 : n*s ≤ (1-η)*T^2+1 := by
    have hks : k*s ≤ 1 := by
      linarith only [h2,hη,mul_le_mul_of_nonneg_right hk hs.le,
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by decide : 4 ≤ 6)) hs.le]
    linarith only [hks,mul_le_mul_of_nonneg_right h2 (sq_nonneg T),
      congrArg (fun z => z*s) h5]
  have h7 : 6 ≤ η*T^2 := by
    linarith only [(div_le_iff₀ hη).mp ht,mul_le_mul_of_nonneg_left
      (by nlinarith : T ≤ T^2) hη.le]
  let L := 1 + n * (s/(1-s))
  have hL : L ≤ (1-η/2)*T^2 := by
    unfold L
    rw [← mul_div_assoc, ← le_sub_iff_add_le', div_le_iff₀ (sub_pos.mpr h4)]
    linarith only [h6,h7,h3,hs,show 0 ≤ η*s*T^2 by positivity]
  have hL' : 0 ≤ L := by
    have := sub_pos.mpr h4
    unfold L
    positivity
  refine ⟨h4,hL',sub_le_self _ (by positivity),?_⟩
  have hp : 0 ≤ 1-η/2 := by linarith
  have h8 : (1-η/2)^4 ≤ 1-η/2 := pow_le_of_le_one hp (by linarith) (by decide)
  have h9 := pow_le_pow_left₀ hL' hL 4
  rw [mul_pow, ← pow_mul] at h9
  change L^4 + L^4 ≤ _
  linarith only [h9, mul_le_mul_of_nonneg_right h8 (by positivity : 0 ≤ T^8),
    mul_le_mul_of_nonneg_left (by linarith only [h5,Nat.cast_nonneg (α := ℝ) k] :
      2*T^8 ≤ (n:ℝ)) hp]

private lemma truncate (k : ℕ) (hk : 0 < k) (ht : 2 ≤ T) (hT : T^8 = d) :
    ∃ j : ℕ, 0 < j ∧ j ≤ k ∧ j ≤ 2*T^4 ∧
      d * min (√(↑((k+1)/2 : ℕ) : ℝ) / d) (1 / (2*T^6)) ≤
        √(↑((j+1)/2 : ℕ) : ℝ) := by
  have ht' : 0 < T := by linarith
  have hd' : 0 < (d:ℝ) := hT ▸ (by positivity : 0 < T^8)
  let K := ⌈T^4⌉₊
  have hK : (K:ℝ) ≤ 2*T^4 := by
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ T^4),
      one_le_pow₀ (n:=4) (by linarith : 1 ≤ T)]
  rcases le_total k K with hle|hle
  · refine ⟨k,hk,le_rfl,(Nat.cast_le.mpr hle).trans hK,?_⟩
    apply (mul_le_mul_of_nonneg_left (min_le_left _ _) hd'.le).trans
    rw [mul_div_cancel₀ _ hd'.ne']
  · have hp : 0 < K := Nat.ceil_pos.mpr (by positivity)
    refine ⟨K,hp,hle,hK,?_⟩
    apply (mul_le_mul_of_nonneg_left (min_le_right _ _) hd'.le).trans
    have h1 : (K:ℝ) ≤ 2*(↑((K+1)/2 : ℕ) : ℝ) := by
      exact_mod_cast (show K ≤ 2*((K+1)/2) by omega)
    have h2 : T^4 ≤ (K:ℝ) := Nat.le_ceil _
    have h3 : d*(1/(2*T^6)) = T^2/2 := by rw [← hT]; field_simp
    rw [h3]
    exact Real.le_sqrt_of_sq_le (by linarith only [h1,h2,show 0 ≤ T^4 by positivity])

/-- Uniform finite form of the global bound, with no upper restriction on k. -/
theorem lower_uniform (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ k : ℕ, 0 < k →
      (1-ε) * min (√(↑((k+1)/2 : ℕ) : ℝ) / d) (1 / (2*(d:ℝ)^((3:ℝ)/4))) ≤
        ρ d (2*d+k) := by
  let η := min ε (1/2)
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1/2 := min_le_right _ _
  have hη'' : η ≤ ε := min_le_left _ _
  have hhalf : 0 < η/2 := by positivity
  obtain ⟨T₀,hbelow⟩ := rank_below (η/2) (η/2) hhalf (by linarith) hhalf
  filter_upwards [eventually_gt_atTop 0,
    scale_top.eventually (eventually_ge_atTop (max T₀ (max 2 (6/η))))] with d hd ht
  intro k hk
  rw [← scale_six]
  let T := scale d
  have hT := scale_eight d
  simp only [max_le_iff] at ht
  have hlarge : 2 ≤ T := ht.2.1
  have htp := scale_pos hd
  have hd' : 0 < (d:ℝ) := by positivity
  have hηp : 0 < 1-η := by linarith
  have hhp := half_pos hk
  let l := min (√(↑((k+1)/2 : ℕ) : ℝ) / d) (1 / (2*T^6))
  have hl : 0 < l := by unfold l T; positivity
  let s := (1-η)*l
  have hs : 0 < s := mul_pos hηp hl
  apply le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hη'' 1) hl.le)
  change s ≤ ρ d (2*d+k)
  obtain ⟨j,hj,hjk,hjT,hds⟩ := truncate k hk hlarge hT
  have hmono := rho_mono (n := 2*d+j) (m := 2*d+k) hd (by omega) (by omega)
  apply le_trans _ hmono
  by_contra! hbad
  obtain ⟨x,hx⟩ := feasible_rho hd (by omega : 2 ≤ 2*d+j)
  have hc := code_mono hx hbad.le
  have hs' : s ≤ (1-η)*(1/(2*T^6)) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hηp.le
  obtain ⟨hs1,hB⟩ := small_ceiling hη hη' hlarge ht.2.2 hT rfl hjT hs hs'
  have h1 := hbelow hc hs hs1 hj rfl hT ht.1 hB
  have h2 : d*s ≤ (1-η)*√(↑((j+1)/2 : ℕ) : ℝ) := by
    unfold s
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hds hηp.le
  linarith only [h1,h2,mul_pos hη (sqrt_pos.mpr (half_pos hj))]

/-- Corollary 10.3, global lower bound. -/
theorem lower (k : ℕ → ℕ) (hk : ∀ᶠ d in atTop, 0 < k d) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop,
      (1-ε) * min (√(↑((k d+1)/2 : ℕ) : ℝ) / d) (1 / (2*(d:ℝ)^((3:ℝ)/4))) ≤
        ρ d (2*d+k d) := by
  filter_upwards [lower_uniform ε he,hk] with d h hd
  exact h (k d) hd

end SC.Growth
