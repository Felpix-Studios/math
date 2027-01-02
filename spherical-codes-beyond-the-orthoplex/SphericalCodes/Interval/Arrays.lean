import SphericalCodes.Interval.Bridge
import SphericalCodes.Interval.Grid

/-! # Comparing the three arrays with their integral operators -/

noncomputable section
namespace SC.Interval
open Kernel Limit
open PaperStatements.Interval (Aligned Convergence Scale)

variable {k : ℕ} {X : ℕ → Sample k} {c : ℝ} {D A K : ℕ → Square} {d a b : Square}

theorem scale_iff : Scale X c ↔ Regime X c :=
  ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.dim,h.scale⟩⟩

theorem aligned_iff : Aligned X D A K ↔
    (∀ n, Represents (X n).D (D n)) ∧
    (∀ n, Represents (X n).A (A n)) ∧
    (∀ n, Represents (X n).K (K n)) := by
  constructor
  · intro h
    have H n := (grid_id_iff ..).mp (h n)
    exact ⟨fun n => (H n).1,fun n => (H n).2.1,fun n => (H n).2.2⟩
  · rintro ⟨hd,ha,hk⟩ n
    exact (grid_id_iff ..).mpr ⟨hd n,ha n,hk n⟩

lemma exists_aligned (X : ℕ → Sample k) : ∃ D A K, Aligned X D A K := by
  choose D A K h using fun n => exists_grid (X n) (Equiv.refl _)
  exact ⟨D,A,K,h⟩

theorem convergence_iff (hc : Aligned X D A K) :
    Convergence D A K d a b ↔ Converges X (integralOp d) (integralOp a) (integralOp b) := by
  obtain ⟨hd,ha,hk⟩ := aligned_iff.mp hc
  have hD := limit_iff hd (represents_op d)
  have hA := limit_iff ha (represents_op a)
  have hK := limit_iff hk (represents_op b)
  exact ⟨fun h => ⟨hD.mp h.1,hA.mp h.2.1,hK.mp h.2.2⟩,
    fun h => ⟨hD.mpr h.d,hA.mpr h.a,hK.mpr h.k⟩⟩

theorem strong_iff (hc : Aligned X D A K) :
    PaperStatements.Interval.Strong D A K d a b ↔
      AllStrong X (integralOp d) (integralOp a) (integralOp b) := by
  obtain ⟨hd,ha,hk⟩ := aligned_iff.mp hc
  rw [AllStrong,Represents.strong_iff hd (represents_op d),
    Represents.strong_iff ha (represents_op a),Represents.strong_iff hk (represents_op b)]
  rfl

end SC.Interval
