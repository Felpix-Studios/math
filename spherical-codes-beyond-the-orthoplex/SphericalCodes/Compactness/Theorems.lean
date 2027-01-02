import SphericalCodes.Compactness.Truncation
import SphericalCodes.Compactness.Operators

/-! # Simultaneous compactness of bounded step operators

Use a single lexicographic sort for the countable family comprising both
vectors in every retained rank-one term, at every approximation level and
for every matrix. Compactness for each operator follows from the uniform
truncation error. Compactness of the product supplies one subsequence.
-/

noncomputable section
namespace SC.Compactness
open SC.Kernel Filter Finset InnerProductSpace
open scoped Topology

/-- Operator-norm part of Lemma 6.3 for a finite list of real matrices. -/
theorem simultaneous {ι : Type} [Fintype ι] (m : ℕ → ℕ)
    (B : ∀ n, ι → Mat (m n)) (L : ℝ) (hL : 0 ≤ L)
    (hb : ∀ n t i j, (m n:ℝ) * |B n t i j| ≤ L) :
    ∃ (p : ∀ n, Equiv.Perm (Fin (m n))) (φ : ℕ → ℕ) (A : ι → Op), StrictMono φ ∧
      ∀ t, Tendsto (fun n => lift ((B (φ n) t).submatrix (p (φ n)) (p (φ n))))
        atTop (𝓝 (A t)) := by
  choose x y hbxy herr using fun n t j => truncate hL (mesh_pos j) (hb n t)
  let r (j : ℕ) := ⌈L^2 / (mesh j)^2⌉₊
  let α := Σ j, ι × Fin (r j) × Bool
  let z (n : ℕ) (a : α) := if a.2.2.2 then x n a.2.1 a.1 a.2.2.1 else y n a.2.1 a.1 a.2.2.1
  let C (a : α) := L + L / mesh a.1
  have hz (n : ℕ) (a : α) (i : Fin (m n)) : |Real.sqrt (m n) * z n a i| ≤ C a := by
    unfold z
    split
    · exact (hbxy n a.2.1 a.1 a.2.2.1 i).1
    exact (hbxy n a.2.1 a.1 a.2.2.1 i).2
  obtain ⟨p,hp⟩ := vectors (m := m) z C hz
  let F (n : ℕ) (t : ι) := lift ((B n t).submatrix (p n) (p n))
  have hc (t : ι) : IsCompact (closure (Set.range fun n => F n t)) := by
    refine compact_of_approx _ fun ε he => ?_
    obtain ⟨j,hj⟩ := mesh_lt he
    have hk := rank_sum_compact (r := r j)
      (fun i n => step (x n t j i ∘ p n)) (fun i n => step (y n t j i ∘ p n))
      (fun i => hp ⟨j,t,i,true⟩) (fun i => hp ⟨j,t,i,false⟩)
    exact ⟨_, hk, fun n => ⟨_, subset_closure (Set.mem_range_self n),
      (lift_error (p n) (B n t) (x n t j) (y n t j)).trans ((herr n t j).trans hj.le)⟩⟩
  obtain ⟨A,-,φ,hφ,ht⟩ := (isCompact_univ_pi hc).tendsto_subseq (x := F)
    (fun n t _ => subset_closure (Set.mem_range_self n))
  exact ⟨p,φ,A,hφ,tendsto_pi_nhds.mp ht⟩

end SC.Compactness
