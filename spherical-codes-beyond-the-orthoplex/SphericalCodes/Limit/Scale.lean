import SphericalCodes.Limit.Defs
import SphericalCodes.Blocks.Limit
import SphericalCodes.Kernel.Hilbert
import SphericalCodes.Bounds.Limits

/-!
# The number of pairs and the common error

The defect budget is bounded uniformly on bounded scales. The unpaired
labels therefore cost only O(√d) dimensions at the chosen cutoff. This
also gives the scale conversion from d to the number of pairs.
-/

noncomputable section
namespace SC.Limit
open EndStatement Kernel Filter
open scoped RealInnerProductSpace Topology

lemma ceiling_pos : ∀ᶠ d : ℕ in atTop, ∀ k : ℕ, 0 < k →
    ∀ {s : ℝ} {x : Fin (2*d+k) → Space d}, Code x s → 0 < s := by
  have h := (common_limits (h := 1) le_rfl).1
  rw [Fixed.kappa_one] at h
  filter_upwards [eventually_gt_atTop 0,h.eventually_const_lt zero_lt_one] with d hd hp
  intro k hk s x hx
  exact lt_of_lt_of_le (pos_of_mul_pos_right hp (Nat.cast_nonneg _))
    ((rho_mono hd (by omega) (by omega : 2*d+2*1-1 ≤ 2*d+k)).trans
      (rho_le (by omega) ⟨x,hx⟩))

lemma budget {k d m b : ℕ} {x : Fin (2*d+k) → Space d} {s C : ℝ}
    (hx : Code x s) (p : Pairing x (Real.sqrt d)⁻¹ m b) (hk : 0 < k) (hd : k ≤ d)
    (hs : 0 < s) (hs' : s ≤ 1/2) (hc : d*s ≤ C) :
    b * (Real.sqrt d)⁻¹ ≤ allowance C ∧ ∑ i, ‖p.U i‖^2 ≤ allowance C := by
  have h := (p.budget hx).trans (defect_budget hx rfl hk (by omega) hs hs' hc)
  have hn : 0 ≤ ∑ i, ‖p.U i‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp : 0 ≤ b * (Real.sqrt d)⁻¹ := by positivity
  constructor <;> linarith

namespace Regime
variable {k : ℕ} {X : ℕ → Sample k} {c : ℝ} (hr : Regime X c)

include hr

lemma ceiling : Tendsto (fun n => (X n).s) atTop (𝓝 0) := by
  have hd : Tendsto (fun n => ((X n).d:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hr.dim
  refine (hr.scale.div_atTop hd).congr' ?_
  filter_upwards [hr.dim.eventually (eventually_gt_atTop 0)] with n hn
  rw [mul_div_cancel_left₀ _ (by positivity : ((X n).d:ℝ) ≠ 0)]

lemma s_pos (hp : 0 < k) : ∀ᶠ n in atTop, 0 < (X n).s := by
  filter_upwards [hr.dim.eventually ceiling_pos] with n h
  exact h _ hp (X n).code

lemma nonneg (hp : 0 < k) : 0 ≤ c := by
  apply ge_of_tendsto hr.scale
  filter_upwards [hr.s_pos hp] with n hn
  exact mul_nonneg (Nat.cast_nonneg _) hn.le

lemma conditions (hp : 0 < k) : ∀ᶠ n in atTop,
    k ≤ (X n).d ∧ 0 < (X n).s ∧ (X n).s ≤ 1/2 ∧ (X n).d*(X n).s ≤ c+1 := by
  exact (hr.dim.eventually (eventually_ge_atTop k)).and ((hr.s_pos hp).and
    ((hr.ceiling.eventually_le_const (by norm_num)).and
      (hr.scale.eventually_le_const (by linarith))))

lemma accounting (hp : 0 < k) : ∀ᶠ n in atTop,
    (X n).b * (Real.sqrt (X n).d)⁻¹ ≤ allowance (c+1) ∧
      ∑ i, ‖(X n).p.U i‖^2 ≤ allowance (c+1) := by
  filter_upwards [hr.conditions hp] with n h
  exact budget (X n).code (X n).p hp h.1 h.2.1 h.2.2.1 h.2.2.2

lemma fraction (hp : 0 < k) :
    Tendsto (fun n => ((X n).b:ℝ) / (X n).d) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := allowance (c+1))).div_atTop
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hr.dim))
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ h
  filter_upwards [hr.accounting hp] with n hn
  dsimp only [Function.comp_apply]
  have hu := div_le_div_of_nonneg_right hn.1 (Real.sqrt_nonneg (X n).d)
  rwa [← div_eq_mul_inv,div_div,Real.mul_self_sqrt (by positivity)] at hu

lemma ratio (hp : 0 < k) :
    Tendsto (fun n => ((X n).m:ℝ) / (X n).d) atTop (𝓝 1) := by
  have hd : Tendsto (fun n => ((X n).d:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hr.dim
  have ht := (((tendsto_const_nhds (x := (k:ℝ))).div_atTop hd).sub
    (hr.fraction hp)).div_const 2
  have h := ht.const_add 1
  norm_num at h
  refine h.congr' ?_
  filter_upwards [hr.dim.eventually (eventually_gt_atTop 0)] with n hn
  have he : 2*((X n).m:ℝ)+(X n).b = 2*(X n).d + k := by exact_mod_cast (X n).p.count
  field_simp
  linarith

lemma m_pos (hp : 0 < k) : ∀ᶠ n in atTop, 0 < (X n).m := by
  filter_upwards [(hr.ratio hp).eventually_const_lt zero_lt_one] with n h
  by_contra! ht
  simp [Nat.eq_zero_of_le_zero ht] at h

lemma ms (hp : 0 < k) : Tendsto (fun n => (X n).m * (X n).s) atTop (𝓝 c) := by
  have ht := (hr.ratio hp).mul hr.scale
  rw [one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [hr.dim.eventually (eventually_gt_atTop 0)] with n hn
  field_simp

lemma error (hp : 0 < k) : Tendsto (fun n => hs (X n).err) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · exact fun _ h => Eventually.of_forall fun _ => h.trans_le (hs_nonneg _)
  intro ε hε
  have hc : 0 < c+1 := by linarith [hr.nonneg hp]
  filter_upwards [hr.dim.eventually (Blocks.projected_clip (c+1) ((ε/2)^2) hc (by positivity)),
    hr.conditions hp] with n h hd
  have ht := h (k := k) rfl hp (by have := hd.1; omega) (X n).code hd.2.1 hd.2.2.2 (X n).Y
  rw [Sample.err,hs,hsSq_lift]
  exact (Real.sqrt_le_iff.mpr ⟨by positivity,ht⟩).trans_lt (half_lt_self hε)

end Regime

end SC.Limit
