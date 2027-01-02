import GraphSphericity.Axes.Defs

/-!
# Ordered pairs, singletons and their witnesses

At each induction step we retain the original vertex type. The set U
specifies which vertices have already been assigned a role.
-/

noncomputable section
namespace GS.Selection
open Axes Finset

variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]

structure Plan (U : Finset V) (m : ℕ) where
  p : Fin m → Bool → V
  S : Finset V
  h : ℕ
  r : Fin m → Bool → ℝ
  bound : h ≤ m
  inside : ∀ i b, p i b ∈ U
  inj : Function.Injective (fun z : Fin m × Bool => p z.1 z.2)
  singles : S ⊆ U
  apart : ∀ i b, p i b ∉ S
  count : 2*m + S.card = U.card
  radial : ∀ i j : Fin m, i.val < h → j < i → conflict G (p i) (p j) →
    0 < sign G (p i false) (p j false) * residual G (p i) (p j) (r i) (r j)
  free : ∀ i : Fin m, h ≤ i.val →
    (univ.filter fun j => j < i ∧ conflict G (p i) (p j)).card ≤
      (S.filter fun x => triangle G (p i false) (p i true) x = 1).card

variable {G} {U : Finset V} {m : ℕ}

/-- If the radial inequalities suffice, the first group is the whole list. -/
def ofRadial [DecidableEq V] (p : Fin m → Bool → V) (r : Fin m → Bool → ℝ)
    (hp : ∀ i b, p i b ∈ U) (hi : Function.Injective (fun z : Fin m × Bool => p z.1 z.2))
    (hr : ∀ i j : Fin m, j < i → conflict G (p i) (p j) →
      0 < sign G (p i false) (p j false) * residual G (p i) (p j) (r i) (r j)) :
    Plan G U m := by
  let Z := univ.image (fun z : Fin m × Bool => p z.1 z.2)
  have hz : Z ⊆ U := image_subset_iff.mpr fun z _ => hp z.1 z.2
  have hc : Z.card = 2*m := by simp [Z,card_image_of_injective _ hi,mul_comm]
  refine ⟨p,U \ Z,m,r,le_rfl,hp,hi,sdiff_subset,?_,?_,fun i j _ => hr i j,?_⟩
  · intro i b e
    exact (mem_sdiff.mp e).2 (mem_image.mpr ⟨(i,b),mem_univ _,rfl⟩)
  · rw [card_sdiff_of_subset hz,← hc,Nat.add_sub_of_le (card_le_card hz)]
  · intro i h
    exact (i.isLt.not_ge h).elim

/-- The accounting identity and disjointness give the required equivalence
without prescribing any ordering on the singletons. -/
theorem Plan.labels [Fintype V] (P : Plan G univ m) :
    ∃ e : ((Fin m × Bool) ⊕ ↥P.S) ≃ V,
      (∀ i b, e (.inl (i,b)) = P.p i b) ∧ (∀ x, e (.inr x) = x.val) := by
  let f : ((Fin m × Bool) ⊕ ↥P.S) → V := Sum.elim (fun z => P.p z.1 z.2) Subtype.val
  have hf : Function.Injective f := by
    rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (P.inj he)
    · exact (P.apart _ _ (show P.p i.1 i.2 ∈ P.S from
        (show P.p i.1 i.2 = j.val from he).symm ▸ j.property)).elim
    · exact (P.apart _ _ (show P.p j.1 j.2 ∈ P.S from
        (show i.val = P.p j.1 j.2 from he) ▸ i.property)).elim
    · exact congrArg Sum.inr (Subtype.ext he)
  have hc : Fintype.card ((Fin m × Bool) ⊕ ↥P.S) = Fintype.card V := by
    simpa [mul_comm] using P.count
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hc⟩),
    fun _ _ => rfl,fun _ => rfl⟩

end GS.Selection
