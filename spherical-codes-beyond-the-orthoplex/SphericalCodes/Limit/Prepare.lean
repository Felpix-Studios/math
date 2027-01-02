import SphericalCodes.Limit.Scale
import SphericalCodes.Pairing.Project
import SphericalCodes.Pairing.Extract

/-! # Starting from an arbitrary sequence of spherical codes -/

noncomputable section
namespace SC.Limit
open EndStatement Kernel Filter
open scoped Topology

variable {k : ℕ} {c : ℝ}

/-- In large dimensions every input admits the pairing and the projection
used to form a sample. No preliminary choice of labels is assumed. -/
theorem prepare (hp : 0 < k) (C : ℝ) (hc : 0 < C) :
    ∀ᶠ d : ℕ in atTop, ∀ (s : ℝ) (x : Fin (2*d+k) → Space d), Code x s →
      d*s ≤ C → ∃ (m b : ℕ) (p : Pairing x (Real.sqrt d)⁻¹ m b),
        Nonempty (Projected p s) := by
  have hr := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop
  have ht := hr.const_mul (allowance C * C)
  rw [mul_zero] at ht
  have hu : Tendsto (fun d : ℕ => C / (d:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [ceiling_pos,eventually_ge_atTop k,hr.eventually_le_const
    (by norm_num : (0:ℝ) < 1/4),hu.eventually_le_const (by norm_num : (0:ℝ) < 0.01),
    ht.eventually_le_const (by norm_num : (0:ℝ) < 0.01)] with d hpos hd hd' hu ht
  intro s x hx hC
  have hd₀ : (0:ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hs := hpos _ hp hx
  have hsv := ((le_div_iff₀' hd₀).mpr hC).trans hu
  obtain ⟨m,b,⟨p⟩⟩ := extract hx (by linarith : s < 1/8) hd'
  refine ⟨m,b,p,project p hx hs hsv ?_⟩
  have hb := (budget hx p hp hd hs (by linarith) hC).1
  have hb' := mul_le_mul hb hC (by positivity) (by unfold allowance; dsimp; positivity)
  have hr' : 0 < Real.sqrt d := by positivity
  have he : b * (Real.sqrt d)⁻¹ * (d*s) * (Real.sqrt d)⁻¹ = b*s := by
    field_simp
    rw [Real.sq_sqrt hd₀.le]
  exact he.ge.trans ((mul_le_mul_of_nonneg_right hb' (by positivity : 0 ≤ (Real.sqrt d)⁻¹)).trans ht)

/-- Early dimensions may be absent. All chosen arrays on the tail come
from the specified codes, with no change of ceiling. -/
theorem prepare_sequence (hp : 0 < k) (d : ℕ → ℕ) (s : ℕ → ℝ)
    (x : ∀ i, Fin (2*d i+k) → Space (d i)) (hd : Tendsto d atTop atTop)
    (hs : Tendsto (fun i => d i * s i) atTop (𝓝 c))
    (hx : ∀ᶠ i in atTop, Code (x i) (s i)) :
    ∃ X : ℕ → Sample k, Regime X c ∧ ∀ᶠ i in atTop, ∃ (hc : Code (x i) (s i)) (m b : ℕ)
      (p : Pairing (x i) (Real.sqrt (d i))⁻¹ m b) (Y : Projected p (s i)),
      X i = ⟨d i,s i,x i,hc,m,b,p,Y⟩ := by
  let P := fun i (Z : Sample k) => ∃ (hc : Code (x i) (s i)) (m b : ℕ)
    (p : Pairing (x i) (Real.sqrt (d i))⁻¹ m b) (Y : Projected p (s i)),
    Z = ⟨d i,s i,x i,hc,m,b,p,Y⟩
  have he : ∀ᶠ i in atTop, ∃ Z, P i Z := by
    filter_upwards [hx,hd.eventually (prepare hp (|c|+1) (by positivity)),
      hs.eventually_le_const (show c < |c|+1 by linarith [le_abs_self c])] with i hi h h'
    obtain ⟨m,b,p,⟨Y⟩⟩ := h _ _ hi h'
    exact ⟨_,hi,m,b,p,Y,rfl⟩
  obtain ⟨_,Z,_⟩ := he.exists
  let _ : Nonempty (Sample k) := ⟨Z⟩
  have hall (i : ℕ) : ∃ Z, (∃ Z, P i Z) → P i Z := by
    by_cases h : ∃ Z, P i Z
    · exact ⟨_,fun _ => h.choose_spec⟩
    · exact ⟨Z,fun he => (h he).elim⟩
  choose X hX using hall
  have htail := he.mono hX
  refine ⟨X,⟨hd.congr' ?_,hs.congr' ?_⟩,htail⟩
  · filter_upwards [htail] with i hi
    obtain ⟨_,_,_,_,_,he⟩ := hi
    rw [he]
  · filter_upwards [htail] with i hi
    obtain ⟨_,_,_,_,_,he⟩ := hi
    rw [he]

theorem optimal_samples (hh : 1 ≤ k) :
    ∃ X : ℕ → Sample (2*k), Regime X (Fixed.kappa k) := by
  let s := fun d => ρ d (2*d+2*k)
  have h (d : ℕ) : ∃ x : Fin (2*d+2*k) → Space d, 0 < d → Code x (s d) := by
    by_cases hd : 0 < d
    · obtain ⟨x,hx⟩ := feasible_rho hd (by omega : 2 ≤ 2*d+2*k)
      exact ⟨x,fun _ => hx⟩
    · exact ⟨0,fun h => (hd h).elim⟩
  choose x hx using h
  obtain ⟨X,hX,_⟩ := prepare_sequence (show 0 < 2*k by omega) id s x tendsto_id
    (common_limits hh).2 ((eventually_gt_atTop 0).mono hx)
  exact ⟨X,hX⟩

end SC.Limit
