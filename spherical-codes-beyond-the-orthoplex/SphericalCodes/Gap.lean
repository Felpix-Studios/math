import SphericalCodes.Gap.Limit
import SphericalCodes.Constructions.AllOrders

/-! # The small-gap regime for optimal codes -/

noncomputable section
namespace SC.Gap
open EndStatement Limit Kernel Filter Asymptotics
open scoped Topology

variable {X : ℕ → Sample 2}

def Optimal (X : ℕ → Sample 2) : Prop :=
  ∀ᶠ n in atTop, (X n).s = ρ (X n).d (2*(X n).d+2)

lemma optimal_regime (hd : Tendsto (fun n => (X n).d) atTop atTop) (ho : Optimal X) :
    Regime X 1 := by
  have h := (common_limits (h:=1) le_rfl).2
  rw [Fixed.kappa_one] at h
  refine ⟨hd,(h.comp hd).congr' ?_⟩
  filter_upwards [ho] with n hn
  rw [hn]
  rfl

private lemma rate :
    (fun d : ℕ => 1 / (d:ℝ)^((7:ℝ)/2)) =o[atTop] (fun d => 1/((d:ℝ)+1)^2) := by
  apply (isLittleO_iff_tendsto (fun d : ℕ => (by positivity : (1:ℝ)/((d:ℝ)+1)^2 ≠ 0).elim)).mpr
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 4
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ ht
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
  have hp : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp' : 0 < (d:ℝ) := by linarith
  have hr : (d:ℝ)^3 ≤ (d:ℝ)^((7:ℝ)/2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
  have hm := pow_le_pow_left₀ (by positivity : 0 ≤ (d:ℝ)+1)
    (show (d:ℝ)+1 ≤ 2*d by linarith) 2
  rw [one_div (((d:ℝ)+1)^2),div_inv_eq_mul,one_div,inv_mul_eq_div,div_le_div_iff₀ (by positivity) hp']
  linarith only [hr,mul_le_mul_of_nonneg_right hm hp'.le]

lemma optimum_rate : (fun d : ℕ => ρ d (2*d+2) - base d) =o[atTop]
    (fun d => 1/((d:ℝ)+1)^2) :=
  (Constructions.all_orders_no_log Rigidity.twoExtraLower).trans_isLittleO rate

theorem optimal_small (hd : Tendsto (fun n => (X n).d) atTop atTop) (ho : Optimal X) :
    Small X := by
  refine (optimum_rate.comp_tendsto hd).congr' ?_ EventuallyEq.rfl
  filter_upwards [ho] with n hn
  rw [excess,hn]
  rfl

theorem trace_optimal (hd : Tendsto (fun n => (X n).d) atTop atTop) (ho : Optimal X) :
    Tendsto (fun n => tr (X n).K) atTop (𝓝 1) :=
  trace_tendsto (optimal_regime hd ho) (optimal_small hd ho)

theorem optimal_strong_iff {A K : Op} (hd : Tendsto (fun n => (X n).d) atTop atTop)
    (ho : Optimal X) (hl : TraceLoss X A K) :
    Strong (fun n => (X n).A) A ↔ tr K = 1 :=
  strong_iff (optimal_regime hd ho) hl (optimal_small hd ho)

end SC.Gap
