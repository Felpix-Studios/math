import SphericalCodes.Blocks.Errors
import SphericalCodes.Pairing.Budget

/-! # Uniform clipping for bounded dimension times ceiling -/

noncomputable section
namespace SC.Blocks
open EndStatement Filter Spectral Finset
open scoped Topology

/-- The same vanishing error controls the three changes and all four signs,
uniformly over the size of the paired part and the projection used. -/
theorem projected_clip (c ε : ℝ) (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ {n k m b : ℕ} {x : Fin n → Space d} {s : ℝ},
      n = 2*d+k → 0 < k → n ≤ 3*d → Code x s → 0 < s → d*s ≤ c →
      ∀ {P : Pairing x (√(d:ℝ))⁻¹ m b} (Y : Projected P s), frobSq (common Y) ≤ ε := by
  let L := 1 + allowance c + 3*c
  have ha : 0 ≤ allowance c := by unfold allowance; dsimp; positivity
  have hl : 1 ≤ L := by unfold L; linarith
  have hL : 0 < L := by linarith
  have hη : ∀ᶠ η : ℝ in 𝓝[>] 0, 32*(3*η*L + 12*η^2*L^2) < ε := by
    have h : Continuous (fun η : ℝ => 32*(3*η*L + 12*η^2*L^2)) := by fun_prop
    exact h.continuousWithinAt.tendsto.eventually_lt_const (by simpa using he)
  obtain ⟨η,hu,hη⟩ := (hη.and self_mem_nhdsWithin).exists
  obtain ⟨C,_,hC⟩ := clip_center hL (show 0 < η from hη)
  let δ (d : ℕ) := (√(d:ℝ))⁻¹
  have ht : Tendsto δ atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  let f (u : ℝ) := 32*(10000000*L^2*(u + allowance c*c*u) +
    (3*η*L + 12*η^2*L^2 + C*√u))
  have hf : Continuous f := by unfold f; fun_prop
  have h1 : ∀ᶠ d in atTop, f (δ d) < ε :=
    (hf.continuousAt.tendsto.comp ht).eventually_lt_const (by simpa [f] using hu)
  have h2 : ∀ᶠ d in atTop, c*(δ d)^2 < 1/2 :=
    ((tendsto_const_nhds (x := c)).mul (ht.pow 2)).eventually_lt_const (by norm_num)
  have h3 : ∀ᶠ d in atTop, allowance c*c*δ d < 1 :=
    ((tendsto_const_nhds (x := allowance c*c)).mul ht).eventually_lt_const (by simp)
  filter_upwards [h1,h2,h3,eventually_gt_atTop 0] with d h1 h2 h3 hd
  intro n k m b x s hn hk hn' hx hs hc' P Y
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hδ : 0 < δ d := by unfold δ; positivity
  have hid : d*(δ d)^2 = 1 := by
    rw [show δ d = (√(d:ℝ))⁻¹ from rfl,inv_pow,Real.sq_sqrt hd'.le,mul_inv_cancel₀ hd'.ne']
  have hs' : s ≤ c*(δ d)^2 := by
    calc
      s = d*s*(δ d)^2 := by rw [mul_comm (d:ℝ) s,mul_assoc,hid,mul_one]
      _ ≤ _ := by gcongr
  have hs'' := hs'.trans h2.le
  have hp := (P.budget hx).trans (defect_budget hx hn hk hn' hs hs'' hc')
  have hu' : 0 ≤ ∑ i, ‖P.U i‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hb : b*δ d ≤ allowance c := by linarith only [hp,hu']
  have hb' : b*s ≤ allowance c*c*δ d := by
    calc
      (b:ℝ)*s ≤ b*(c*(δ d)^2) := by gcongr
      _ = b*δ d*(c*δ d) := by ring
      _ ≤ allowance c*(c*δ d) := by gcongr
      _ = _ := by ring
  have huL : ∑ i, ‖P.U i‖^2 ≤ L := by
    unfold L
    linarith only [hc,hp,ha,show 0 ≤ b*δ d by positivity]
  have hm : (m:ℝ) ≤ 3*d := by exact_mod_cast (show m ≤ 3*d by have := P.count; omega)
  have hm' : m*s ≤ L := by
    unfold L
    linarith only [ha,hc',mul_le_mul_of_nonneg_right hm hs.le]
  have hE := error_bound Y hx hs (by linarith) hδ hl huL hm' (hb'.trans h3.le)
  have hK := hC hs.le (K_psd Y) ((K_trace Y).trans huL)
    (fun i => (K_diag Y i).trans ((Growth.center_bound P hx i).trans (half_le_self hδ.le)))
    (K_sum Y hx hs.le huL)
  exact (common_bound Y).trans ((mul_le_mul_of_nonneg_left
    (add_le_add (hE.trans (by gcongr)) hK) (by norm_num : (0:ℝ) ≤ 32)).trans h1.le)

end SC.Blocks
