import SphericalCodes.Strong.Convergence
import SphericalCodes.Limit.Scale

/-! # Strong convergence at the first minimum -/

noncomputable section
open scoped Topology
open Filter SC.Kernel
namespace SC.Limit

variable {k : ℕ} {X : ℕ → Sample k} {D A K : Op}

theorem strong_D (hr : Regime X 1) (hp : 0 < k)
    (ha : Admissible 1 1 D A K) (hw : Weak (fun n => (X n).D) D)
    (hk : Strong (fun n => (X n).K) K) (hd : hsSq D = hsSq (J-K)) :
    Strong (fun n => (X n).D) D :=
  envelope_D (hr.s_pos hp)
    (strong_envelope (hr.m_pos hp) (hr.ms hp) (hr.error hp) ha.bdK.hs hk) ha hw hd

theorem strong_absA (hr : Regime X 1) (hp : 0 < k)
    (ha : Admissible 1 1 D A K) (hw : Weak (fun n => (X n).A) A)
    (hk : Strong (fun n => (X n).K) K)
    (hA : hsSq A + 1 - tr K = hsSq (J-K)) (hl : TraceLoss X A K)
    (ht : Tendsto (fun n => tr (X n).K) atTop (𝓝 1)) :
    Strong (fun n => (X n).absA) (J-K) :=
  envelope_absA (hr.s_pos hp)
    (strong_envelope (hr.m_pos hp) (hr.ms hp) (hr.error hp) ha.bdK.hs hk) ha hw hA hl ht

theorem strong_iff (hr : Regime X 1) (hp : 0 < k)
    (ha : Admissible 1 1 D A K) (hw : Weak (fun n => (X n).D) D)
    (hk : Strong (fun n => (X n).K) K) (hd : hsSq D = hsSq (J-K)) (hl : TraceLoss X A K) :
    (Strong (fun n => (X n).D) D ∧ Strong (fun n => (X n).A) A ∧
      Strong (fun n => (X n).K) K) ↔ Tendsto (fun n => tr (X n).K) atTop (𝓝 (tr K)) := by
  rw [← strong_A_iff ha.bdA.hs hl]
  exact ⟨fun h => h.2.1, fun h => ⟨strong_D hr hp ha hw hk hd,h,hk⟩⟩

end SC.Limit
