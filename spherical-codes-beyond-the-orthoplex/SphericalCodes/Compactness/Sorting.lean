import Mathlib

/-! # One order for countably many bounded rows

The tuples of quantized values can be ordered directly in the lexicographic
order on a countable product. Every finite prefix is then monotone, so
each of its fibers consists of consecutive original intervals.
-/

noncomputable section
namespace SC.Compactness
open Filter
open scoped Topology

def mesh (j : ℕ) : ℝ := 1 / ((j:ℝ)+1)

theorem mesh_pos (j : ℕ) : 0 < mesh j := by unfold mesh; positivity

theorem mesh_lt {ε : ℝ} (he : 0 < ε) : ∃ j, mesh j < ε :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const he).exists

variable {m : ℕ → ℕ}

private theorem quantize (x : ∀ n, Fin (m n) → ℝ) (L : ℝ)
    (hx : ∀ n i, |x n i| ≤ L) (j : ℕ) :
    ∃ (r : ℕ) (v : Fin r → ℝ) (b : ∀ n, Fin (m n) → Fin r),
      ∀ n i, |x n i - v (b n i)| < mesh j := by
  obtain ⟨A, -, hA, hcov⟩ := (isCompact_Icc (a := -L) (b := L)).finite_cover_balls (mesh_pos j)
  let _ := hA.fintype
  have hh (n : ℕ) (i : Fin (m n)) : ∃ a : A, |x n i - a.val| < mesh j := by
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (hcov (abs_le.mp (hx n i)))
    obtain ⟨hmem,hlt⟩ := Set.mem_iUnion.mp ha
    exact ⟨⟨a,hmem⟩,by simpa [Real.dist_eq] using Metric.mem_ball.mp hlt⟩
  choose c hc using hh
  let f := Fintype.equivFin A
  refine ⟨_,fun a => (f.symm a).val, fun n i => f (c n i), ?_⟩
  intro n i
  simpa only [Equiv.symm_apply_apply] using hc n i

private theorem prefix_mono {r : ℕ → ℕ} (j : ℕ) :
    Monotone (fun x : Lex (∀ k, Fin (r k)) =>
      toLex (fun k : Fin (j+1) => x k.val)) := by
  intro x y h
  by_contra! h'
  obtain ⟨k,he,hk⟩ := h'
  refine h.not_gt ⟨k.val, fun t ht => ?_, hk⟩
  exact he ⟨t,ht.trans k.isLt⟩ ht

/-- Each fixed coordinate is uniformly approximated, after a common
permutation, by a uniformly bounded number of consecutive cells. -/
theorem sorting {α : Type} [Countable α] (x : ∀ n, α → Fin (m n) → ℝ)
    (L : α → ℝ) (hx : ∀ n a i, |x n a i| ≤ L a) :
    ∃ p : ∀ n, Equiv.Perm (Fin (m n)), ∀ a ε, 0 < ε →
      ∃ (β : Type) (_ : Fintype β) (_ : LinearOrder β) (v : β → ℝ)
        (c : ∀ n, Fin (m n) → β), (∀ n, Monotone (c n)) ∧
          ∀ n i, |x n a (p n i) - v (c n i)| < ε := by
  cases isEmpty_or_nonempty α
  · exact ⟨fun _ => Equiv.refl _, fun a => isEmptyElim a⟩
  obtain ⟨t,ht⟩ := exists_surjective_nat (α × ℕ)
  choose r v b hb using fun k => quantize (m := m)
    (fun n => x n (t k).1) (L (t k).1) (fun n i => hx n _ i) (t k).2
  let z (n : ℕ) (i : Fin (m n)) : Lex (∀ k, Fin (r k)) := toLex fun k => b k n i
  let p (n : ℕ) := Tuple.sort (z n)
  refine ⟨p, fun a ε he => ?_⟩
  obtain ⟨j,hj⟩ := mesh_lt he
  obtain ⟨k,hk⟩ := ht (a,j)
  let β := Lex (∀ l : Fin (k+1), Fin (r l.val))
  let c (n : ℕ) (i : Fin (m n)) : β := toLex fun l => z n (p n i) l.val
  refine ⟨β, inferInstance, inferInstance, fun w => v k (w (Fin.last k)), c, ?_, ?_⟩
  · intro n
    exact (prefix_mono k).comp (Tuple.monotone_sort (z n))
  intro n i
  have h := hb k n (p n i)
  rw [hk] at h
  exact h.trans hj

end SC.Compactness
