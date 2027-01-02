import SphericalCodes.Growth.Parameter
import SphericalCodes.Growth.CrossTerms
import SphericalCodes.Growth.Projection
import SphericalCodes.Growth.Boundary

/-! # Pairing and the lower bounds of Sections 8–10

The joint statements use extended real limsup and liminf, so an
unbounded sequence does not require separate cases.
-/

noncomputable section
namespace SC.Growth
open EndStatement Filter Asymptotics Real
open scoped Topology

theorem pairing_limsup {d k : ℕ → ℕ} {s : ℕ → ℝ}
    {x : ∀ i, Fin (2*d i+k i) → Space (d i)} (hd : Tendsto d atTop atTop)
    (h : ∀ᶠ i in atTop, 0 < k i ∧ 0 < s i ∧ s i < 1 ∧ Code (x i) (s i))
    (hp : limsup (fun i => (psi (2*d i+k i) (k i) (s i) : EReal)) atTop < 1) :
    Paired d k s x := by
  obtain ⟨t,h₁,h₂⟩ := EReal.exists_between_coe_real hp
  rw [← EReal.coe_one,EReal.coe_lt_coe_iff] at h₂
  apply pairing_limit hd h (sub_pos.mpr h₂)
  filter_upwards [eventually_lt_of_limsup_lt h₁] with i hi
  rw [sub_sub_cancel]
  exact (EReal.coe_lt_coe_iff.mp hi).le

theorem full_rank_exists {d k m b : ℕ → ℕ} {s δ : ℕ → ℝ}
    {x : ∀ i, Fin (2*d i+k i) → Space (d i)}
    (P : ∀ i, Pairing (x i) (δ i) (m i) (b i)) (hd : Tendsto d atTop atTop)
    (h : ∀ᶠ i in atTop, Code (x i) (s i) ∧ 1 ≤ k i ∧ 0 < s i ∧ 0 < δ i)
    (hδ : Tendsto δ atTop (𝓝 0)) (hs : s =o[atTop] δ)
    (hm : (fun i => (m i:ℝ)) ~[atTop] (fun i => (d i:ℝ)))
    (hb : Tendsto (fun i => b i * s i) atTop (𝓝 0))
    (hl : Tendsto (fun i => s i * mass (P i)) atTop (𝓝 0))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in atTop, ∃ Y : Projected (P i) (s i),
      (k i+1)/2 ≤ nullity Y ∧ (1-ε)*√(nullity Y:ℝ) ≤ d i*s i := by
  have hs' := hs.trans_tendsto hδ
  have h' : ∀ᶠ i in atTop, Code (x i) (s i) ∧ 1 ≤ k i ∧ 0 < s i ∧ s i ≤ 1 ∧ 0 < δ i := by
    filter_upwards [h,hs'.eventually_le_const zero_lt_one] with i hi hsi
    exact ⟨hi.1,hi.2.1,hi.2.2.1,hsi,hi.2.2.2⟩
  filter_upwards [full_rank P hd h' hδ hm hb hl ε he,h,hs'.eventually_le_const
    (by norm_num : (0:ℝ)<0.01),hb.eventually_le_const (by norm_num : (0:ℝ)<0.01)]
    with i hr hi hsi hbi
  obtain ⟨Y⟩ := SC.project (P i) hi.1 hi.2.2.1 hsi hbi
  exact ⟨Y,hr Y⟩

private lemma to_liminf {a : ℝ} {u : ℕ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, a-ε ≤ u i) :
    (a:EReal) ≤ liminf (fun i => (u i:EReal)) atTop := by
  by_contra! hlt
  obtain ⟨t,h₁,h₂⟩ := EReal.exists_between_coe_real hlt
  apply h₁.not_ge
  refine le_liminf_of_le (h := ?_)
  filter_upwards [h (a-t) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp h₂))] with i hi
  rw [sub_sub_cancel] at hi
  exact EReal.coe_le_coe_iff.mpr hi

theorem alternative_liminf (k : ℕ → ℕ) (s : ℕ → ℝ) (hk : ∀ᶠ d in atTop, 0 < k d)
    (h : ∀ᶠ d in atTop, 0 < s d ∧ s d < 1 ∧ Feasible d (2*d+k d) (s d)) :
    1 ≤ liminf (fun d : ℕ => (max (d*s d / √(↑((k d+1)/2 : ℕ) : ℝ))
      (psi (2*d+k d) (k d) (s d)) : EReal)) atTop := by
  rw [← EReal.coe_one]
  exact to_liminf (alternative k s hk h)

theorem large_excess_liminf (k : ℕ → ℕ)
    (hk : Tendsto (fun d => (k d:ℝ)/√(d:ℝ)) atTop atTop) :
    ((1/2:ℝ) : EReal) ≤ liminf (fun d : ℕ =>
      (((d:ℝ)^((3:ℝ)/4) * ρ d (2*d+k d) : ℝ) : EReal)) atTop := by
  exact to_liminf (large_excess k hk)

end SC.Growth
