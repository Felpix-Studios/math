import GraphSphericity.Axes.Defs

/-! # Choosing the initial pairs from a prescribed subset -/

noncomputable section
namespace GS.Residue
open Finset

/-- After taking n pairs in T, two vertices still remain in U. -/
lemma pack {V : Type} [DecidableEq V] (U T : Finset V) (n : ℕ)
    (ht : T ⊆ U) (ht' : 2*n ≤ T.card) (hu : 2*(n+1) ≤ U.card) :
    ∃ p : Fin (n+1) → Bool → V, (∀ i b, p i b ∈ U) ∧
      Function.Injective (fun z : Fin (n+1) × Bool => p z.1 z.2) ∧
      ∀ i : Fin (n+1), i.val < n → ∀ b, p i b ∈ T := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n × Bool) ≤ Fintype.card ↥T by simpa [mul_comm] using ht')
  let R := univ.image fun z => (f z).val
  have hr : R.card ≤ 2*n := card_image_le.trans (by simp [mul_comm])
  have hrem : 2 ≤ (U \ R).card := by
    have h := le_card_sdiff R U
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card Bool ≤ Fintype.card ↥(U \ R) by simpa using hrem)
  let p (i : Fin (n+1)) (b : Bool) :=
    Fin.lastCases (motive := fun _ => V) (g b).val (fun j => (f (j,b)).val) i
  have hn (z : Fin n × Bool) (b : Bool) : (f z).val ≠ (g b).val := by
    intro he
    exact (mem_sdiff.mp (g b).property).2 (mem_image.mpr ⟨z,mem_univ _,he⟩)
  refine ⟨p,?_,?_,?_⟩
  · intro i b
    induction i using Fin.lastCases with
    | last => simpa [p] using (mem_sdiff.mp (g b).property).1
    | cast j => simpa [p] using ht (f (j,b)).property
  · rintro ⟨i,b⟩ ⟨j,c⟩
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp only
    · intro he
      have h := g.injective (Subtype.ext (by simpa [p] using he) : g b = g c)
      rw [h]
    · intro he
      exact (hn _ _ (by simpa [p] using he.symm)).elim
    · intro he
      exact (hn _ _ (by simpa [p] using he)).elim
    · rename_i i j
      intro he
      have h := f.injective (Subtype.ext (by simpa [p] using he) : f (i,b) = f (j,c))
      exact congrArg (fun z : Fin n × Bool => (z.1.castSucc,z.2)) h
  · intro i hi b
    induction i using Fin.lastCases with
    | last => simp at hi
    | cast j => simp [p]

end GS.Residue
