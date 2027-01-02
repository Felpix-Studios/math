import SphericalCodes.Trace.Pairing

/-!
# Passing from weak to strong convergence

Test weak convergence against the limit itself. A convergent upper
bound for the squared norms suffices when its limit is exact. For
the mixed block we instead know the limit of the squared distances.
-/

noncomputable section
open scoped Topology
open Filter SC.Kernel
namespace SC.Limit

variable {B : Op} {X Y : ℕ → Op} {u : ℕ → ℝ} {c : ℝ}

lemma hsSq_of_strong (hx : Strong X B) (hb : HS B) (hf : ∀ n, HS (X n)) :
    Tendsto (fun n => hsSq (X n)) atTop (𝓝 (hsSq B)) := by
  have ht : Tendsto (fun n => hs (X n)) atTop (𝓝 (hs B)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hx
    rw [Real.norm_eq_abs,abs_le]
    have hl := hs_sub_le (hf n) ((hf n).sub hb)
    have hu := hs_add_le ((hf n).sub hb) hb
    rw [sub_sub_cancel] at hl
    rw [sub_add_cancel] at hu
    constructor <;> linarith
  simpa only [hs_sq hb,hs_sq (hf _)] using ht.pow 2

lemma strong_by_squeeze (hf : ∀ n, HS (X n - B)) (hu : Tendsto u atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, hsSq (X n - B) ≤ u n) : Strong X B := by
  have ht := squeeze_zero' (Eventually.of_forall fun n => hsSq_nonneg (hf n)) h hu
  simpa only [Strong,hs,Real.sqrt_zero] using ht.sqrt

lemma strong_of_upper (hx : Weak X B) (hb : HS B) (hf : ∀ n, HS (X n))
    (hu : Tendsto u atTop (𝓝 (hsSq B))) (h : ∀ᶠ n in atTop, hsSq (X n) ≤ u n) :
    Strong X B := by
  have hp := hx B hb
  rw [pairing_self hb] at hp
  have ht : Tendsto (fun n => u n + hsSq B - 2 * pairing (X n) B) atTop (𝓝 0) := by
    convert (hu.add_const (hsSq B)).sub (hp.const_mul 2) using 2
    ring
  refine strong_by_squeeze (fun n => (hf n).sub hb) ht ?_
  filter_upwards [h] with n hn
  unfold pairing
  linarith

lemma hsSq_of_distance (hx : Weak X B) (hb : HS B)
    (hd : Tendsto (fun n => hsSq (X n - B)) atTop (𝓝 c)) :
    Tendsto (fun n => hsSq (X n)) atTop (𝓝 (hsSq B + c)) := by
  have hp := hx B hb
  rw [pairing_self hb] at hp
  have ht := ((hp.const_mul 2).sub_const (hsSq B)).add hd
  rw [show 2*hsSq B - hsSq B = hsSq B by ring] at ht
  refine ht.congr fun n => ?_
  unfold pairing
  ring

lemma strong_trans (hx : Strong X B) (hy : Tendsto (fun n => hs (Y n - X n)) atTop (𝓝 0))
    (hb : HS B) (hf : ∀ n, HS (X n)) (hg : ∀ n, HS (Y n)) :
    Strong Y B := by
  have ht : Tendsto (fun n => hs (Y n - X n) + hs (X n - B)) atTop (𝓝 0) := by
    simpa using hy.add hx
  refine squeeze_zero (fun _ => hs_nonneg _) (fun n => ?_) ht
  simpa only [sub_add_sub_cancel] using
    hs_add_le ((hg n).sub (hf n)) ((hf n).sub hb)

end SC.Limit
