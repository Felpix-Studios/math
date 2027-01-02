import PaperStatements

/-!
# Assignments of unordered pairs

A two-coloring on unordered pairs allows arbitrary diagonal values.
Only pairs of distinct labels are tested in either formulation.
-/

namespace GS.Core
open EndStatement

/-- The graphs and all assignments of pairs have the same feasible dimensions. -/
theorem dichotomy_iff (N d : ℕ) :
    (∀ G : SimpleGraph (Fin N), Strict G d) ↔
    ∀ c : Sym2 (Fin N) → Bool, ∃ x : Fin N → Space d, Function.Injective x ∧
      ∀ i j, i ≠ j → (c s(i,j) = true → dist (x i) (x j) < 1) ∧
        (c s(i,j) = false → 1 < dist (x i) (x j)) := by
  constructor
  · intro h c
    let G := SimpleGraph.fromRel (fun i j => c s(i,j) = true)
    obtain ⟨x,hx,ht⟩ := h G
    refine ⟨x,hx,fun i j hij => ⟨fun he => (ht i j hij).1 ⟨hij,Or.inl he⟩,?_⟩⟩
    intro hn
    apply (ht i j hij).2
    rintro ⟨_,he|he⟩
    · simp [hn] at he
    · rw [Sym2.eq_swap,hn] at he
      contradiction
  · intro h G
    classical
    let c := Sym2.lift (α := Fin N) (β := Bool)
      ⟨fun i j => decide (G.Adj i j),fun i j => by simp only [G.adj_comm i j]⟩
    obtain ⟨x,hx,ht⟩ := h c
    refine ⟨x,hx,fun i j hij => ?_⟩
    simpa [c] using ht i j hij

theorem dichotomy (h : Universal) : PaperStatements.Dichotomy := by
  intro N hn
  exact ⟨(dichotomy_iff ..).mp (h N hn).1,fun d hd =>
    (h N hn).2 ((dichotomy_iff N d).mpr hd)⟩

end GS.Core
