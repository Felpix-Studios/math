import SphericalCodes.Gap.Finite
import SphericalCodes.Limit.Scale

/-! # The mixed gap and strong convergence -/

noncomputable section
namespace SC.Gap
open Limit Kernel Filter Asymptotics
open scoped Topology

variable {X : ℕ → Sample 2} {A K : Op}

private lemma base_zero (hg : Regime X 1) :
    Tendsto (fun n => base (X n).d) atTop (𝓝 0) := by
  have h : Tendsto (fun n => ((X n).d:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hg.dim
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)) h)

lemma d_excess (hg : Regime X 1) :
    Tendsto (fun n => (X n).d * excess (X n)) atTop (𝓝 0) := by
  have ht := (hg.scale.sub_const 1).add ((base_zero hg).const_mul 2)
  norm_num at ht
  refine ht.congr fun n => ?_
  have h : (((X n).d:ℝ)+2)*base (X n).d = 1 := mul_one_div_cancel (by positivity)
  unfold excess
  linarith

lemma m_excess (hg : Regime X 1) :
    Tendsto (fun n => ((X n).d+1:ℝ) * excess (X n)) atTop (𝓝 0) := by
  have ht := (d_excess hg).add (hg.ceiling.sub (base_zero hg))
  norm_num at ht
  exact ht.congr fun n => by rw [add_mul,one_mul]; rfl

private def remainder (Z : Sample 2) := 2000000000*(Z.d*excess Z) + base Z.d

private lemma remainder_zero (hg : Regime X 1) :
    Tendsto (fun n => remainder (X n)) atTop (𝓝 0) := by
  simpa [remainder] using ((d_excess hg).const_mul 2000000000).add (base_zero hg)

/-- A gap certified by the actual vectors, possibly smaller than the one
from the projection's recorded ceiling. -/
structure ValidGap (τ : Sample 2 → ℝ) : Prop where
  code (Z : Sample 2) : EndStatement.Code Z.x (base Z.d + τ Z)
  le (Z : Sample 2) : τ Z ≤ excess Z

private lemma valid_excess : ValidGap excess :=
  ⟨fun Z => by rw [excess,add_sub_cancel]; exact Z.code, fun _ => le_rfl⟩

variable {τ : Sample 2 → ℝ}

private lemma estimate (hv : ValidGap τ) (hg : Regime X 1) :
    ∀ᶠ n in atTop, (X n).b = 0 ∧ |1-tr (X n).K| ≤
      1/2*((X n).d+1:ℝ)*(X n).d*τ (X n) + remainder (X n) := by
  filter_upwards [hg.dim.eventually (eventually_ge_atTop (10^15)),
    hg.ceiling.eventually_lt_const (by norm_num : (0:ℝ)<1/8),
    (m_excess hg).eventually_le_const (by norm_num : (0:ℝ)<1/10^15)] with n hd hs ht
  have he : excess (X n) ≤ 1/10^15/((X n).d+1:ℝ) := by
    rwa [le_div_iff₀ (by positivity),mul_comm]
  have h := trace_estimate_of_code (X n) hd hs (hv.code _) ((hv.le _).trans he)
  refine ⟨h.1,h.2.trans ?_⟩
  unfold remainder
  gcongr
  exact hv.le _

lemma all_paired (hg : Regime X 1) : ∀ᶠ n in atTop, (X n).b = 0 :=
  (estimate valid_excess hg).mono fun _ h => h.1

theorem ValidGap.mixed (hv : ValidGap τ) (hg : Regime X 1) (hl : TraceLoss X A K)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, 1 - tr K - ε ≤
      1/2*((X n).d+1:ℝ)*(X n).d*τ (X n) + hsSq ((X n).A - A) := by
  have ht := (remainder_zero hg).add hl
  filter_upwards [estimate hv hg,ht.eventually_lt_const
    (by linarith : 0+tr K < tr K+ε)] with n hn h
  linarith only [h,(abs_le.mp hn.2).2]

/-- The mixed gap in Theorem 7.3, allowing any valid ceiling. -/
theorem mixed (hg : Regime X 1) (hl : TraceLoss X A K) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, 1 - tr K - ε ≤
      1/2*((X n).d+1:ℝ)*(X n).d*((X n).s - 1/((X n).d+2:ℝ)) + hsSq ((X n).A - A) :=
  valid_excess.mixed hg hl ε he

private lemma strong_sq {Y : ℕ → Op} (hy : Strong Y A) :
    Tendsto (fun n => hsSq (Y n-A)) atTop (𝓝 0) := by
  have h : Tendsto (fun n => hs (Y n-A)^2) atTop (𝓝 (0^2)) := Tendsto.pow hy 2
  rw [zero_pow (by decide : 2 ≠ 0)] at h
  refine h.congr fun n => ?_
  by_cases hf : HS (Y n-A)
  · exact hs_sq hf
  have hz : hsSq (Y n-A) = 0 := Real.sSup_of_not_bddAbove hf
  simp [hs,hz]

theorem ValidGap.second_order (hv : ValidGap τ) (hg : Regime X 1) (hl : TraceLoss X A K)
    (ha : Strong (fun n => (X n).A) A) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, 2*(1 - tr K) - ε ≤ ((X n).d+1:ℝ)*(X n).d*τ (X n) := by
  filter_upwards [hv.mixed hg hl (ε/4) (by positivity),
    (strong_sq ha).eventually_lt_const (show 0 < ε/4 by positivity)] with n h1 h2
  linarith only [h1,h2]

/-- Eventual inequalities express the liminf without requiring an upper
bound for the scaled gaps. -/
theorem second_order (hg : Regime X 1) (hl : TraceLoss X A K)
    (ha : Strong (fun n => (X n).A) A) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, 2*(1 - tr K) - ε ≤
      ((X n).d+1:ℝ)*(X n).d*((X n).s - 1/((X n).d+2:ℝ)) :=
  valid_excess.second_order hg hl ha ε he

/-- The gap is little-o of the inverse squared number of pairs. -/
def Small (X : ℕ → Sample 2) : Prop :=
  (fun n => excess (X n)) =o[atTop] (fun n => 1/((X n).d+1:ℝ)^2)

lemma ValidGap.scaled_zero (hv : ValidGap τ) (hg : Regime X 1)
    (hs : (fun n => τ (X n)) =o[atTop] (fun n => 1/((X n).d+1:ℝ)^2)) :
    Tendsto (fun n => ((X n).d+1:ℝ)*(X n).d*τ (X n)) atTop (𝓝 0) := by
  have hm : Tendsto (fun n => ((X n).d+1:ℝ)*τ (X n)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ (Eventually.of_forall fun n =>
      mul_le_mul_of_nonneg_left (hv.le _) (by positivity)) (m_excess hg)
    filter_upwards [hg.dim.eventually (eventually_ge_atTop (10^6))] with n hn
    have h : base (X n).d ≤ base (X n).d + τ (X n) :=
      (Rigidity.twoExtraLower _ hn).trans (rho_le (by omega) ⟨_,hv.code _⟩)
    exact mul_nonneg (by positivity) (by linarith)
  have ht := ((isLittleO_iff_tendsto (fun n => (by positivity :
    (1:ℝ)/((X n).d+1:ℝ)^2 ≠ 0).elim)).mp hs).sub hm
  rw [sub_zero] at ht
  refine ht.congr fun n => ?_
  rw [one_div,div_inv_eq_mul]
  ring

lemma scaled_zero (hg : Regime X 1) (hs : Small X) :
    Tendsto (fun n => ((X n).d+1:ℝ)*(X n).d*excess (X n)) atTop (𝓝 0) :=
  valid_excess.scaled_zero hg hs

theorem ValidGap.trace_tendsto (hv : ValidGap τ) (hg : Regime X 1)
    (hs : (fun n => τ (X n)) =o[atTop] (fun n => 1/((X n).d+1:ℝ)^2)) :
    Tendsto (fun n => tr (X n).K) atTop (𝓝 1) := by
  have ht := ((hv.scaled_zero hg hs).const_mul (1/2)).add (remainder_zero hg)
  norm_num at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [estimate hv hg] with n h
  rw [Real.norm_eq_abs,abs_sub_comm]
  exact h.2.trans_eq (by ring)

theorem trace_tendsto (hg : Regime X 1) (hs : Small X) :
    Tendsto (fun n => tr (X n).K) atTop (𝓝 1) :=
  valid_excess.trace_tendsto hg hs

theorem mixed_loss (hg : Regime X 1) (hl : TraceLoss X A K) (hs : Small X) :
    Tendsto (fun n => hsSq ((X n).A-A)) atTop (𝓝 (1-tr K)) :=
  ((trace_tendsto hg hs).sub hl).congr fun _ => sub_sub_cancel _ _

theorem strong_iff_of_trace (hl : TraceLoss X A K)
    (h : Tendsto (fun n => tr (X n).K) atTop (𝓝 1)) :
    Strong (fun n => (X n).A) A ↔ tr K = 1 := by
  have ht : Tendsto (fun n => hsSq ((X n).A-A)) atTop (𝓝 (1-tr K)) :=
    (h.sub hl).congr fun _ => sub_sub_cancel _ _
  constructor
  · intro ha
    exact (sub_eq_zero.mp (tendsto_nhds_unique ht (strong_sq ha))).symm
  · intro h
    rw [h,sub_self] at ht
    simpa [Strong,Kernel.hs] using ht.sqrt

theorem strong_iff (hg : Regime X 1) (hl : TraceLoss X A K) (hs : Small X) :
    Strong (fun n => (X n).A) A ↔ tr K = 1 :=
  strong_iff_of_trace hl (trace_tendsto hg hs)

end SC.Gap
