import SphericalCodes.Growth.Threshold
import SphericalCodes.Pairing.Project

/-! # Uniform lower bound below the transition ceiling -/

noncomputable section
namespace SC.Growth
open EndStatement Real

private lemma ceiling_bound {η s : ℝ} (hs : 0 < s) (hη : 0 < η) (hη' : η ≤ 1/1000) :
    ceiling s η ≤ (1+17*η)*s ∧ (1+η)^2*(1+17*η) ≤ 1+71*η := by
  have he : η ≤ 1 := by linarith
  have h2 := pow_le_of_le_one hη.le he (by decide : (2:ℕ) ≠ 0)
  have h3 := pow_le_of_le_one hη.le he (by decide : (3:ℕ) ≠ 0)
  constructor
  · unfold ceiling
    linarith only [mul_le_mul_of_nonneg_right h2 hs.le, mul_le_mul_of_nonneg_right h3 hs.le]
  · linarith only [h2,h3]

private lemma conclude_rank {s m d L D H η : ℝ} (hs : 0 < s) (hm : 0 ≤ m)
    (hd : 0 ≤ d) (hl : 0 ≤ L) (hh : 0 ≤ H)
    (hη : 0 < η) (hη' : η ≤ 1/1000) (hdm : m ≤ (1+η)*d)
    (hsl : s*L ≤ η^3/100) (hD : D ≤ 102*η)
    (h : ((1-η) - (1+η)*(2*D + 2*√(ceiling s η * L))) * H ≤
      (1+η) * (ceiling s η * m)) :
    (1-500*η)*H ≤ d*s := by
  obtain ⟨hc,hc'⟩ := ceiling_bound hs hη hη'
  have hc2 : ceiling s η ≤ 2*s := by
    linarith only [hc,mul_le_mul_of_nonneg_right hη' hs.le,hs]
  have hroot : √(ceiling s η * L) ≤ η := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨hη.le,?_⟩
    linarith only [mul_le_mul_of_nonneg_right hc2 hl,hsl,
      mul_le_mul_of_nonneg_right hη' (sq_nonneg η),sq_nonneg η]
  have hleft : 1-413*η ≤ (1-η) - (1+η)*(2*D + 2*√(ceiling s η * L)) := by
    have h1 : 2*D + 2*√(ceiling s η * L) ≤ 206*η := by linarith
    linarith only [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1+η),
      mul_le_mul_of_nonneg_right (by linarith : η ≤ 1) hη.le]
  have hright : (1+η)*(ceiling s η*m) ≤ (1+71*η)*(d*s) := by
    have h1 := mul_le_mul hc hdm hm (by positivity)
    linarith only [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1+η),
      mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ d*s)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+71*η)
  linarith only [h,hright,mul_le_mul_of_nonneg_right hleft hh,
    mul_nonneg (sq_nonneg η) hh,mul_nonneg hη.le hh]

/-- Uniform form of Proposition 10.1. Each input error has an absolute
tolerance depending only on the requested relative loss. -/
theorem full_rank_uniform (ε : ℝ) (he : 0 < ε) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ {d n k m b : ℕ} {s δ : ℝ} {x : Fin n → Space d}
      (P : Pairing x δ m b), Code x s → n = 2*d+k → 1 ≤ k → 0 < s → s ≤ 1 →
      0 < δ → δ ≤ ξ → m ≤ (1+ξ)*d → b*s ≤ ξ → s*mass P ≤ ξ →
      ∀ Y : Projected P s, (k+1)/2 ≤ nullity Y ∧ (1-ε)*√(nullity Y:ℝ) ≤ d*s := by
  let a := min (1/1000) (ε/500)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1/1000 := min_le_left _ _
  have h1 : a ≤ 1 := by linarith
  have h2 : a^3 ≤ a^2 := by linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg a)]
  have h3 : a^3/100 ≤ a := by linarith only [h2,pow_le_of_le_one ha.le h1 (by decide : (2:ℕ) ≠ 0),ha]
  refine ⟨a^3/100,by positivity,?_⟩
  intro d n k m b s δ x P h hn hk hs hs' hδ hδ' hm hb hl Y
  have hb' : 80*b*s ≤ a^2 := by linarith only [hb,h2,sq_nonneg a]
  obtain ⟨hr,hr'⟩ := projected_rank_full P h Y hn hk hs hδ ha h1 hb'
  have hD : 101*δ + 100*b*s^2 ≤ 102*a := by
    linarith only [hδ'.trans h3,hb,mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ b*s),
      pow_le_of_le_one ha.le h1 (by decide : (3:ℕ) ≠ 0)]
  have hdm : (m:ℝ) ≤ (1+a)*d := hm.trans (by gcongr)
  refine ⟨hr,le_trans ?_ (conclude_rank hs (by positivity) (by positivity) (mass_nn P)
    (by positivity) ha ha' hdm hl hD hr')⟩
  exact mul_le_mul_of_nonneg_right
    (by linarith only [show a ≤ ε/500 from min_le_right _ _]) (sqrt_nonneg _)

open Filter Asymptotics in
open scoped Topology in
/-- The full nullity bound along arbitrary sequences. Only the eventual
upper bound s ≤ 1 is needed here from the condition s = o(δ). -/
theorem full_rank {d k m b : ℕ → ℕ} {s δ : ℕ → ℝ}
    {x : ∀ i, Fin (2*d i+k i) → Space (d i)}
    (P : ∀ i, Pairing (x i) (δ i) (m i) (b i)) (hd : Tendsto d atTop atTop)
    (h : ∀ᶠ i in atTop, Code (x i) (s i) ∧ 1 ≤ k i ∧ 0 < s i ∧ s i ≤ 1 ∧ 0 < δ i)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hm : (fun i => (m i:ℝ)) ~[atTop] (fun i => (d i:ℝ)))
    (hb : Tendsto (fun i => b i * s i) atTop (𝓝 0))
    (hl : Tendsto (fun i => s i * mass (P i)) atTop (𝓝 0))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ Y : Projected (P i) (s i),
      (k i+1)/2 ≤ nullity Y ∧ (1-ε)*√(nullity Y:ℝ) ≤ d i*s i := by
  obtain ⟨ξ,hξ,hbound⟩ := full_rank_uniform ε he
  have hd' := hd.eventually (eventually_gt_atTop 0)
  have hm' := (isEquivalent_iff_tendsto_one
    (hd'.mono fun _ hi => by positivity : ∀ᶠ i in atTop, (d i:ℝ) ≠ 0)).mp hm
  filter_upwards [h,hd',hm'.eventually_le_const (show 1 < 1+ξ by linarith),
    hδ.eventually_le_const hξ,hb.eventually_le_const hξ,hl.eventually_le_const hξ]
    with i hi hi' hmi hδi hbi hli
  obtain ⟨hx,hk,hs,hs',hp⟩ := hi
  exact hbound (P i) hx rfl hk hs hs' hp hδi ((div_le_iff₀ (by positivity)).mp hmi) hbi hli

variable {d n k : ℕ} {s T B η : ℝ} {x : Fin n → Space d}

private theorem rank_scale (h : Code x s) (w : Window T s n) (hk : 1 ≤ k)
    (hn : n = 2*d+k) (hT : T^8 = d) (hk' : k ≤ 2*T^6)
    (hη : 0 < η) (hη' : η ≤ 1/1000) (hlarge : 1/η ≤ T)
    (htotal : total x ≤ (η^3/100)*T^6) :
    (1-500*η)*√(↑((k+1)/2 : ℕ) : ℝ) ≤ d*s := by
  obtain ⟨m,b,⟨P⟩⟩ := SC.extract h w.tiny (by linarith : η ≤ 1/4)
  have hs := w.pos
  have ht := w.tpos
  have het : 1 ≤ T*η := (div_le_iff₀ hη).mp hlarge
  have hds : s * total x ≤ η^3/100 := by
    linarith only [mul_le_mul_of_nonneg_left htotal hs.le, mul_le_mul_of_nonneg_left
      w.small (by positivity : 0 ≤ η^3/100)]
  have hbs : b*s ≤ η^2/100 := by
    have hb : b*η ≤ total x :=
      (le_add_of_nonneg_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (mass_nn P))).trans (P.budget h)
    apply le_of_mul_le_mul_right _ hη
    linarith only [hds,mul_le_mul_of_nonneg_left hb hs.le]
  have hsmall : s ≤ 0.01 := by
    have h1 : T ≤ T^6 := by simpa using pow_le_pow_right₀ w.one (by decide : 1 ≤ 6)
    apply le_of_mul_le_mul_right _ ht
    linarith only [w.small,het,mul_le_mul_of_nonneg_left h1 hs.le,
      mul_le_mul_of_nonneg_left (by linarith : η ≤ 0.01) ht.le]
  have hb' : b*s ≤ 0.01 := by nlinarith
  obtain ⟨Y⟩ := SC.project P h hs hsmall hb'
  have h1 := projected_rank P h Y hn hk hs hη hη (by linarith) (by nlinarith)
  have hdm : (m:ℝ) ≤ (1+η)*d := by
    have hcnt : 2*(m:ℝ)+b = 2*d+k := by exact_mod_cast P.count.trans hn
    have h2 : 1 ≤ η*T^2 := by
      linarith only [het,mul_le_mul_of_nonneg_left (by nlinarith [w.one] : T ≤ T^2) hη.le]
    rw [← hT] at hcnt ⊢
    linarith only [hcnt,hk',Nat.cast_nonneg (α := ℝ) b,
      mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ T^6)]
  have hsl : s*mass P ≤ η^3/100 := by
    linarith only [mul_le_mul_of_nonneg_left (total_mass P h hη) hs.le,hds,
      mul_nonneg hs.le (mass_nn P)]
  have hD : 101*η + 100*b*s^2 ≤ 102*η := by
    linarith only [mul_le_mul_of_nonneg_right hbs hs.le,
      mul_le_mul_of_nonneg_right (by linarith : s ≤ 1) (sq_nonneg η),
      mul_le_mul_of_nonneg_right (by linarith : η ≤ 1) hη.le]
  exact conclude_rank hs (by positivity) (by positivity) (mass_nn P) (by positivity)
    hη hη' hdm hsl hD h1

/-- A uniform form of Corollary 10.3. In the second alternative, B
can be any upper bound on the cube root of Λ³−2k. -/
theorem rank_below (γ ε : ℝ) (hg : 0 < γ) (hg' : γ ≤ 1) (he : 0 < ε) :
    ∃ T₀ : ℝ, ∀ {d k n : ℕ} {s T B : ℝ} {x : Fin n → Space d},
      Code x s → 0 < s → s < 1 → 1 ≤ k → n = 2*d+k → T^8 = d → T₀ ≤ T →
      Below n k s B γ → (1-ε)*√(↑((k+1)/2 : ℕ) : ℝ) ≤ d*s := by
  let η := min (1/1000) (ε/500)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨T₁,h₁⟩ := pairing γ (η^3/100) hg hg' (by positivity)
  refine ⟨max T₁ (1/η),?_⟩
  intro d k n s T B x h hs hs' hk hn hT ht hB
  obtain ⟨ht₁,hlarge⟩ := max_le_iff.mp ht
  obtain ⟨w,hk',hD⟩ := h₁ h hs hs' hk hn hT ht₁ hB
  apply le_trans _ (rank_scale h w hk hn hT hk' hη (min_le_left _ _) hlarge hD)
  exact mul_le_mul_of_nonneg_right (by linarith only [show η ≤ ε/500 from min_le_right _ _])
    (sqrt_nonneg _)

end SC.Growth
