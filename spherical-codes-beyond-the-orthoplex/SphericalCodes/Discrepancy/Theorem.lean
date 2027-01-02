import SphericalCodes.Discrepancy.Relabel
import SphericalCodes.Limit.Clipping

/-!
# The unrepeated Paley discrepancy

The exact first-order ceiling is attained. The three projected blocks
have the antipodal operator and weak limits. The center traces tend
to one although the limiting center block vanishes, and the discrepancy
persists after taking subsequences and relabeling the pairs.
-/

noncomputable section
open scoped Topology RealInnerProductSpace
open Filter SC.Kernel SC.Limit
namespace SC.Discrepancy

theorem paley :
    ∃ X : ℕ → Sample 2, Regime X 1 ∧
      (∀ n, (X n).s = 1 / (((X n).d:ℝ)+2)) ∧ Converges X J 0 0 ∧
      Tendsto (fun n => hsSq (X n).A) atTop (𝓝 1) ∧
      Tendsto (fun n => tr (X n).K) atTop (𝓝 1) ∧
      (∀ n, ∃ i j, i ≠ j ∧ ⟪(X n).x i,(X n).x j⟫ = (X n).s) ∧
      Weak (fun n => (X n).D) J ∧ Weak (fun n => (X n).A) 0 ∧
      Weak (fun n => (X n).K) 0 ∧
      ∀ u : ℕ → ℕ, Tendsto u atTop atTop →
        ∀ π : (n : ℕ) → Equiv.Perm (Fin (X (u n)).m), ∀ B : Op, HS B →
          ¬ Strong (fun n => ((X (u n)).relabel (π n)).A) B := by
  choose X hX using order_witness
  obtain ⟨hr,hc,ha,ht⟩ := limits order_top hX
  have hp : 0 < 2 := by decide
  exact ⟨X,hr,fun n => (hX n).ceiling.trans (cost_eq (hX n).order),hc,ha,ht,
    fun n => (hX n).attained,(hr.properties hp .diff hc.d).2,
    (hr.properties hp .mixed hc.a).2,(hr.properties hp .center hc.k).2,
    discrepancy hc.a ha⟩

end SC.Discrepancy
