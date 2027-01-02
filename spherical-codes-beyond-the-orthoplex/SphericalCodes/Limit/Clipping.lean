import SphericalCodes.Limit.Scale
import SphericalCodes.Limit.Relabel
import SphericalCodes.Kernel.Rectangle
import SphericalCodes.Trace.Weak

/-! # The three blocks before and after clipping -/

noncomputable section
namespace SC.Limit
open Kernel Blocks Filter
open scoped Topology

inductive Part
| diff
| mixed
| center
deriving DecidableEq

instance : Fintype Part := ⟨{.diff,.mixed,.center},by intro t; cases t <;> simp⟩

variable {k : ℕ}
namespace Sample
variable (Z : Sample k)

def raw : Part → Mat Z.m
| .diff => Blocks.D Z.Y
| .mixed => Blocks.A Z.Y
| .center => Blocks.K Z.Y

def cut (t : Part) : Mat Z.m :=
  clipped (match t with | .center => Z.s | _ => 2*Z.s) (Z.raw t)

lemma cut_relabel (σ : Equiv.Perm (Fin Z.m)) (t : Part) :
    (Z.relabel σ).cut t = (Z.cut t).submatrix σ σ := by
  cases t
  · exact congrArg (clipped (2*Z.s)) (Z.relabel_D σ)
  · exact congrArg (clipped (2*Z.s)) (Z.relabel_A σ)
  · exact congrArg (clipped Z.s) (Z.relabel_K σ)

lemma cut_le (hs : 0 < Z.s) (t : Part) (i j : Fin Z.m) : |Z.cut t i j| ≤ 2*Z.s := by
  cases t
  · exact clip_le (by positivity) _
  · exact clip_le (by positivity) _
  · exact (clip_le hs.le _).trans (by linarith)

lemma cut_error (hs : 0 < Z.s) (t : Part) :
    hsSq (lift (Z.raw t) - lift (Z.cut t)) ≤ hsSq Z.err := by
  rw [← lift_sub,err,hsSq_lift,hsSq_lift]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.sub_apply,← sq_abs]
  have ht := changes Z.Y Z.code hs i j
  apply pow_le_pow_left₀ (abs_nonneg _)
  cases t
  · exact ht.2.2
  · exact ht.2.1
  · exact ht.1

lemma cut_bound (hs : 0 < Z.s) (hm : 0 < Z.m) (t : Part) :
    Bound (lift (Z.cut t)) (2*(Z.m*Z.s)) := by
  rw [mul_left_comm (2:ℝ)]
  exact bound_lift hm (Z.cut_le hs t)

lemma pos_trace : BddAbove (traces Z.K) ∧ tr Z.K ≤ ∑ i, ‖Z.p.U i‖^2 := by
  have h := tr_lift (K_psd Z.Y)
  exact ⟨h.1,h.2.trans_le (K_trace Z.Y)⟩

end Sample

namespace Regime
variable {X : ℕ → Sample k} {c : ℝ} (hr : Regime X c) (hp : 0 < k)
include hr hp

lemma small (t : Part) :
    Tendsto (fun n => ‖lift ((X n).raw t) - lift ((X n).cut t)‖) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (hr.error hp)
  filter_upwards [hr.s_pos hp] with n hn
  exact (norm_le_hs ((lift_fin _).hs.sub (lift_fin _).hs)).trans
    (Real.sqrt_le_sqrt ((X n).cut_error hn t))

lemma cut_iff (t : Part) (B : Op) :
    Tendsto (fun n => lift ((X n).cut t)) atTop (𝓝 B) ↔
    Tendsto (fun n => lift ((X n).raw t)) atTop (𝓝 B) := by
  have ht := tendsto_zero_iff_norm_tendsto_zero.mpr (hr.small hp t)
  constructor
  · intro h
    simpa only [sub_add_cancel,zero_add] using ht.add h
  · intro h
    simpa only [sub_sub_cancel,sub_zero] using h.sub ht

lemma hs_bound (t : Part) : ∀ᶠ n in atTop,
    HS (lift ((X n).raw t)) ∧ hs (lift ((X n).raw t)) ≤ 2*c+2 := by
  filter_upwards [hr.s_pos hp,hr.m_pos hp, (hr.error hp).eventually_le_const zero_lt_one,
    (hr.ms hp).eventually_le_const (show c < c+1/2 by linarith)] with n hn hm he hb
  refine ⟨(lift_fin _).hs,?_⟩
  let U := lift ((X n).raw t)
  let V := lift ((X n).cut t)
  have hu : HS U := (lift_fin _).hs
  have hv : HS V := (lift_fin _).hs
  have hle : hs (U-V) ≤ hs (X n).err := Real.sqrt_le_sqrt ((X n).cut_error hn t)
  have hV : hs V ≤ 2*((X n).m*(X n).s) := ((X n).cut_bound hn hm t).hs_le (by positivity)
  have h := hs_add_le (hu.sub hv) hv
  rw [sub_add_cancel] at h
  change hs U ≤ _
  linarith

lemma properties {B : Op} (t : Part)
    (h : Tendsto (fun n => lift ((X n).raw t)) atTop (𝓝 B)) :
    Bounded B ∧ Weak (fun n => lift ((X n).raw t)) B := by
  have hb : Bounded B := by
    refine ⟨2*c,mul_nonneg (by norm_num) (hr.nonneg hp),
      bound_limit ((hr.cut_iff hp t B).mpr h) ((hr.ms hp).const_mul 2) ?_⟩
    filter_upwards [hr.s_pos hp,hr.m_pos hp] with n hn hm
    exact (X n).cut_bound hn hm t
  exact ⟨hb,weak_of_tendsto h hb.hs (hr.hs_bound hp t)⟩

end Regime
end SC.Limit
