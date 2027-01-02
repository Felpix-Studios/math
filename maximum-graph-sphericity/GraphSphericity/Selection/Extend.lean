import GraphSphericity.Selection.Plan

/-!
# Appending the last pair

The last pair has enough free singletons by construction. Previous
pairs retain all their free singletons and have the same predecessors.
-/

noncomputable section
namespace GS.Selection
open Axes Finset

variable {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]
  {U W : Finset V} {m : ℕ}

private lemma append_injective (P : Plan G U m) {u : Bool → V} (hu : Function.Injective u)
    (ho : ∀ b, u b ∉ U) :
    Function.Injective (fun z : Fin (m+1) × Bool =>
      (Fin.snoc (α := fun _ => Bool → V) P.p u z.1) z.2) := by
  rintro ⟨i,b⟩ ⟨j,c⟩
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp only [Fin.snoc_castSucc,Fin.snoc_last]
  · intro e
    exact Prod.ext rfl (hu e)
  · intro e
    exact (ho b (e.symm ▸ P.inside _ c)).elim
  · intro e
    exact (ho c (e ▸ P.inside _ b)).elim
  · rename_i i j
    intro e
    have eq : (i,b) = (j,c) := P.inj e
    exact congrArg (fun z : Fin m × Bool => (z.1.castSucc,z.2)) eq

/-- Add a fresh pair and a single fresh vertex from the same positive triangle. -/
def Plan.extend [DecidableEq V] (P : Plan G U m) (hsub : U ⊆ W)
    (hsize : W.card = U.card+3) (u : Bool → V) (z : V)
    (hu : Function.Injective u) (huW : ∀ b, u b ∈ W) (huU : ∀ b, u b ∉ U)
    (hzW : z ∈ W) (hzU : z ∉ U) (huz : ∀ b, u b ≠ z)
    (ht : triangle G (u false) (u true) z = 1)
    (hc : (univ.filter fun i => conflict G u (P.p i)).card ≤
      (P.S.filter fun x => triangle G (u false) (u true) x = 1).card + 1) :
    Plan G W (m+1) := by
  have hzS : z ∉ P.S := fun h => hzU (P.singles h)
  refine ⟨Fin.snoc P.p u,insert z P.S,P.h,Fin.snoc P.r 0,P.bound.trans (Nat.le_succ m),
    ?_,append_injective P hu huU,insert_subset hzW (P.singles.trans hsub),?_,?_,?_,?_⟩
  · intro i b
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact huW b
    | cast i => rw [Fin.snoc_castSucc]; exact hsub (P.inside i b)
  · intro i b
    rw [mem_insert]
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      exact not_or.mpr ⟨huz b, fun h => huU b (P.singles h)⟩
    | cast i =>
      rw [Fin.snoc_castSucc]
      exact not_or.mpr ⟨fun he => hzU (he ▸ P.inside i b),P.apart i b⟩
  · rw [card_insert_of_notMem hzS,hsize,← P.count]
    omega
  · intro i j hi hj
    induction i using Fin.lastCases with
    | last => exact (P.bound.not_gt hi).elim
    | cast i =>
      induction j using Fin.lastCases with
      | last => exact ((Fin.castSucc_lt_last i).not_gt hj).elim
      | cast j =>
        simp only [Fin.snoc_castSucc]
        exact P.radial i j hi (Fin.castSucc_lt_castSucc_iff.mp hj)
  · intro i hi
    rw [card_filter,Fin.sum_univ_castSucc]
    induction i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last,Fin.snoc_castSucc,Fin.castSucc_lt_last,true_and,
        lt_self_iff_false,false_and,if_false,add_zero,← card_filter]
      rw [filter_insert,if_pos ht,card_insert_of_notMem (fun h => hzS (mem_filter.mp h).1)]
      exact hc
    | cast i =>
      have hlast : ¬ Fin.last m < i.castSucc := (Fin.castSucc_lt_last i).not_gt
      simp only [Fin.snoc_castSucc,Fin.castSucc_lt_castSucc_iff,hlast,
        false_and,if_false,add_zero,← card_filter]
      exact (P.free i hi).trans (card_le_card (filter_subset_filter _ (subset_insert _ _)))

end GS.Selection
