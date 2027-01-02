import GraphSphericity.Axes.Defs

/-! # The four-vertex residue containing a positive triangle -/

noncomputable section
namespace GS.Residue
open Axes Finset

/-- Put two vertices of the triangle on one axis, and the third on the other.
The triangle rules out a conflict. -/
lemma small {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (m : ℕ) (hn : U.card = 2*m) (hm : 4*m ≤ U.card + 5)
    (hr : ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ triangle G x y z = 1) :
    ∃ (p : Fin m → Bool → V) (r : Fin m → Bool → ℝ),
      (∀ i b, p i b ∈ U) ∧ Function.Injective (fun z : Fin m × Bool => p z.1 z.2) ∧
      ∀ i j : Fin m, j < i → conflict G (p i) (p j) →
        0 < sign G (p i false) (p j false) * residual G (p i) (p j) (r i) (r j) := by
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz,htri⟩ := hr
  have hcard : ({x,y,z} : Finset V).card = 3 := by simp [hxy,hxz,hyz]
  have hsub : ({x,y,z} : Finset V) ⊆ U := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl <;> assumption
  have hle := card_le_card hsub
  have h2 : m = 2 := by omega
  subst m
  obtain ⟨w,hw⟩ := card_pos.mp
    (show 0 < (U \ {x,y,z}).card by rw [card_sdiff_of_subset hsub]; omega)
  obtain ⟨hw,hwx,hwy,hwz⟩ : w ∈ U ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z := by simpa using hw
  let p (i : Fin 2) (b : Bool) := if i = 0 then (if b then y else x) else (if b then w else z)
  refine ⟨p,0,?_,?_,?_⟩
  · intro i b
    unfold p
    split_ifs <;> assumption
  · rintro ⟨i,b⟩ ⟨j,c⟩
    fin_cases i <;> fin_cases j <;> cases b <;> cases c <;>
      simp [p,hxy,hxz,hyz,hxy.symm,hxz.symm,hyz.symm,hwx,hwy,hwz,hwx.symm,hwy.symm,hwz.symm]
  · intro i j hj hc
    have hi : i = 1 := by omega
    have hj' : j = 0 := by omega
    subst i; subst j
    have hh : triangle G x y z = -1 := hc.2 false
    linarith

end GS.Residue
