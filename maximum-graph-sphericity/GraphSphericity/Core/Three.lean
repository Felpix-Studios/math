import EndStatement
import Mathlib

/-! # Strict unit-distance tests for three vertices on a line -/
noncomputable section
namespace GS.Core
open EndStatement

private def Fits (a : Prop) (x y : ℝ) :=
  0 < |x-y| ∧ (a → |x-y| < 1) ∧ (¬ a → 1 < |x-y|)

/-- Put one vertex at zero. The two incident edges determine the radii.
The remaining edge determines whether to use the same side of zero. -/
private lemma coordinates (a b c : Prop) :
    ∃ x y : ℝ, Fits a 0 x ∧ Fits b 0 y ∧ Fits c x y := by
  classical
  refine ⟨if a then 3/4 else 3/2, (if c then 1 else -1) * (if b then 2/3 else 4/3), ?_⟩
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> norm_num [Fits,ha,hb,hc]

variable {V : Type}

private lemma Fits.symm {G : SimpleGraph V} {u v : V} {x y : ℝ}
    (h : Fits (G.Adj u v) x y) : Fits (G.Adj v u) y x := by
  rw [SimpleGraph.adj_comm,Fits,abs_sub_comm]
  exact h

theorem three [Fintype V] (G : SimpleGraph V) (h : Fintype.card V = 3) : Strict G 1 := by
  let e := (Fintype.equivFinOfCardEq h).symm
  obtain ⟨x,y,h01,h02,h12⟩ := coordinates (G.Adj (e 0) (e 1)) (G.Adj (e 0) (e 2))
    (G.Adj (e 1) (e 2))
  let r : Fin 3 → ℝ := ![0,x,y]
  have hr (i j : Fin 3) (hne : i ≠ j) : Fits (G.Adj (e i) (e j)) (r i) (r j) := by
    fin_cases i <;> fin_cases j
    exacts [(hne rfl).elim,h01,h02,h01.symm,(hne rfl).elim,h12,h02.symm,h12.symm,(hne rfl).elim]
  let z : Space 1 := EuclideanSpace.single 0 (1:ℝ)
  let w (i : V) := r (e.symm i) • z
  have hw (i j : V) (hne : i ≠ j) :
      0 < dist (w i) (w j) ∧ (G.Adj i j → dist (w i) (w j) < 1) ∧
        (¬ G.Adj i j → 1 < dist (w i) (w j)) := by
    have ht := hr _ _ (e.symm.injective.ne hne)
    rw [e.apply_symm_apply,e.apply_symm_apply] at ht
    have he : dist (w i) (w j) = |r (e.symm i) - r (e.symm j)| := by
      simp [w,dist_eq_norm,← sub_smul,norm_smul,z]
    rwa [he]
  exact ⟨w,Function.injective_iff_pairwise_ne.mpr (fun i j h => dist_pos.mp (hw i j h).1),
    fun i j h => (hw i j h).2⟩

end GS.Core
