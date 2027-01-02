import SphericalCodes.Repeat.Distance
import SphericalCodes.Repeat.Pairing
import SphericalCodes.Recovery.Recover

/-! # Recovery of an admissible triple by codes in every large dimension

At even excess use all dimensions for the paired table. At odd excess
use one dimension for a single additional point orthogonal to every pair.
The weights in both constructions are one.
-/

noncomputable section
namespace SC.Repeat
open Filter EndStatement SC.Kernel Real
open scoped Topology

theorem error_tendsto (c : ℝ) : Tendsto (error c) atTop (𝓝 0) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  unfold error
  simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] using
    (((ht.const_div_atTop (98*c^2)).pow 2).const_mul 2).add (ht.const_div_atTop (2*(7*c)^2))

theorem large {c ε : ℝ} (hc : 0 ≤ c) (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ m : ℕ, d ≤ m →
      let C := c + ε/2
      0 < m ∧ 14*C < m ∧ C/(m-7*C) ≤ (c+ε)/d ∧
      (c+ε)/d < 1/8 ∧ 28*C/m ≤ (√(d:ℝ))⁻¹ ∧ (√(d:ℝ))⁻¹ ≤ 1/4 := by
  let C := c + ε/2
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hs := tendsto_sqrt_atTop.comp ht
  have hC : 0 < C := by unfold C; positivity
  filter_upwards [eventually_gt_atTop 0,
    ht.eventually (eventually_gt_atTop (14*C)),
    ht.eventually (eventually_gt_atTop (8*(c+ε))),
    ht.eventually (eventually_gt_atTop (7*C*(c+ε)/(ε/2))),
    hs.eventually (eventually_gt_atTop (28*C)),
    hs.eventually (eventually_gt_atTop 4)] with d hd hd₁ hd₂ hd₃ hd₄ hd₅
  intro m hm
  change 28 * (c+ε/2) < √(d:ℝ) at hd₄
  change 4 < √(d:ℝ) at hd₅
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hm' : (d:ℝ) ≤ m := by exact_mod_cast hm
  have hδ := sqrt_pos.mpr hd'
  refine ⟨hd.trans_le hm,hd₁.trans_le hm',?_,?_,?_,?_⟩
  · change C / (m - 7*C) ≤ _
    rw [div_le_div_iff₀ (by linarith) hd']
    rw [div_lt_iff₀ (by positivity)] at hd₃
    linarith only [hd₃,mul_le_mul_of_nonneg_left hm' (show 0 ≤ c+ε by positivity),
      congrArg (fun x : ℝ => x*(d:ℝ)) (show C = c+ε/2 by rfl)]
  · rw [div_lt_iff₀ hd']
    linarith
  · rw [← one_div,div_le_div_iff₀ (hd'.trans_le hm') hδ]
    linarith only [mul_le_mul_of_nonneg_right hd₄.le hδ.le, sq_sqrt hd'.le,hm']
  · rw [← one_div,div_le_div_iff₀ hδ (by norm_num)]
    linarith

/-- The strong recovery direction of Theorem 6.1, with signed products,
a matching at the specified cutoff, and the actual projected data. -/
theorem recover (h k : ℕ) (hh : 1 ≤ h) (hk : k = 2*h-1 ∨ k = 2*h)
    {c : ℝ} {D A K : Op} (ha : Admissible h c D A K) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∃ x : Fin (2*d+k) → Space d, Code x ((c+ε)/d) ∧
      ∃ (r b : ℕ) (P : Pairing x (√(d:ℝ))⁻¹ r b) (Y : Projected P ((c+ε)/d)),
        hs (lift (Blocks.D Y) - D) < ε ∧ hs (lift (Blocks.A Y) - A) < ε ∧
        hs (lift (Blocks.K Y) - K) < ε := by
  let b := 2*h-k
  let m (d : ℕ) := d+h-b
  have hb : b ≤ 1 := by unfold b; omega
  have hm (d : ℕ) : d ≤ m d := by unfold m; omega
  have ht : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  have hc := ha.nonneg
  have hC : 0 ≤ c + ε/2 := by positivity
  filter_upwards [large hc he, ht.eventually (Recovery.eventually_table ha
    (by positivity : 0 < ε/2)), ht.eventually ((error_tendsto (c+ε/2)).eventually_lt_const
      (by positivity : 0 < (ε/2)^2))] with d hlarge htable herr
  obtain ⟨hm₀,hm₁,hceil,hs,hclose,hδ⟩ := hlarge _ (hm d)
  obtain ⟨T,ι,hp,hD,hA,hK⟩ := htable
  have hdim : Module.finrank ℝ T.V + b ≤ d := by
    have hT := T.dim
    rw [← Fintype.card_congr ι,Fintype.card_fin] at hT
    unfold m at hT
    omega
  have hn : 2*m d + b = 2*d+k := by unfold m b; omega
  obtain ⟨x,hx,P,Y,hy⟩ := realize (point T ι) hdim hb hn (by positivity) hs hδ
    (point_self hC hm₁ hp) (fun i j a a' h => (point_upper hC hm₁ hp i j a a' h).trans hceil)
    (fun i => (point_close hC hm₁ hp i).trans hclose)
  obtain ⟨hd,ha',hk⟩ := close_blocks Y hC hm₁ hp hy
  exact ⟨x,hx,m d,b,P,Y,hd.transfer hm₀ ha.bdD.hs herr he hD,
    ha'.transfer hm₀ ha.bdA.hs herr he hA,hk.transfer hm₀ ha.bdK.hs herr he hK⟩

end SC.Repeat
