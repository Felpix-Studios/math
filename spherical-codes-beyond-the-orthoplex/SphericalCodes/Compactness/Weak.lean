import SphericalCodes.Compactness.Theorems
import SphericalCodes.Kernel.Rectangle
import SphericalCodes.Trace.Weak

/-! # Simultaneous weak limits with the original kernel bounds -/
noncomputable section
namespace SC.Compactness
open Kernel Filter Finset
open scoped Topology

private lemma lift_bound {m : ℕ} {B : Mat m} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ i j, (m:ℝ) * |B i j| ≤ L) : Bound (lift B) L := by
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · have hu : Upper 0 L := by
      intro f g hf hg
      simpa using mul_nonneg (mul_nonneg hL (inner_nn hf one_nonneg)) (inner_nn hg one_nonneg)
    rw [Subsingleton.elim B 0,lift_zero]
    exact ⟨hu,by rwa [neg_zero]⟩
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have ht : ∀ i j, |B i j| ≤ L / m :=
    fun i j => (le_div_iff₀ hp).mpr (by rw [mul_comm]; exact h i j)
  simpa only [mul_div_cancel₀ _ hp.ne'] using bound_lift hm ht

/-- Lemma 6.3 with one bound per kernel and a common sequence of permutations. -/
theorem simultaneous_weak {ι : Type} [Fintype ι] (m : ℕ → ℕ)
    (B : ∀ n, ι → Mat (m n)) (L : ι → ℝ) (hL : ∀ t, 0 ≤ L t)
    (hb : ∀ n t i j, (m n:ℝ) * |B n t i j| ≤ L t) :
    ∃ (p : ∀ n, Equiv.Perm (Fin (m n))) (φ : ℕ → ℕ) (A : ι → Op), StrictMono φ ∧
      ∀ t, let U := fun n => lift ((B (φ n) t).submatrix (p (φ n)) (p (φ n)))
           Tendsto U atTop (𝓝 (A t)) ∧ Weak U (A t) ∧ Bound (A t) (L t) := by
  obtain ⟨p,φ,A,hφ,ha⟩ := simultaneous m B (∑ t, L t) (sum_nonneg fun t _ => hL t)
    (fun n t i j => (hb n t i j).trans (single_le_sum (fun u _ => hL u) (mem_univ t)))
  refine ⟨p,φ,A,hφ,fun t => ?_⟩
  let U := fun n => lift ((B (φ n) t).submatrix (p (φ n)) (p (φ n)))
  have hu (n : ℕ) : Bound (U n) (L t) :=
    lift_bound (hL t) fun i j => hb (φ n) t (p (φ n) i) (p (φ n) j)
  have h := bound_limit (ha t) tendsto_const_nhds (Eventually.of_forall hu)
  exact ⟨ha t, weak_of_tendsto (ha t) h.hsSq_le.1 (C := L t)
    (Eventually.of_forall fun n => ⟨(hu n).hsSq_le.1,(hu n).hs_le (hL t)⟩),h⟩

end SC.Compactness
