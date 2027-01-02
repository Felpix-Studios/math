import GraphSphericity.Axes.Tables

/-! # Independent choices of axis corrections for all tables -/

noncomputable section
namespace GS.Axes

variable {V X : Type} [Fintype X] {m : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : Fin m → Bool → V) (r : Fin m → Bool → ℝ) (u : Fin m → Bool → X → ℝ)

/-- On the diagonal the correction fixes the second-order term of the
squared norm. Each unordered pair of axes fixes two off-diagonal columns. -/
theorem corrections (h : ∀ i j, j < i → conflict G (p i) (p j) →
    0 < sign G (p i false) (p j false) *
      (diff G (p i) (u i) ⬝ᵥ diff G (p j) (u j) + residual G (p i) (p j) (r i) (r j))) :
    ∃ w : Fin m → Bool → Fin m → ℝ,
      (∀ i b, w i b i = k G (p i) b * (r i b - u i b ⬝ᵥ u i b / 2)) ∧
      ∀ i j, j < i → ∀ b c, 0 < sign G (p i b) (p j c) *
        (u i b ⬝ᵥ u j c - r i b - r j c + w i b j * k G (p j) c + k G (p i) b * w j c i) := by
  let J := {z : Fin m × Fin m // z.2 < z.1}
  choose W Z hW using fun z : J =>
    table G (p z.val.1) (p z.val.2) (r z.val.1) (r z.val.2) (u z.val.1) (u z.val.2)
      (h _ _ z.property)
  let w (i : Fin m) (b : Bool) (j : Fin m) :=
    if hji : j < i then W ⟨(i,j),hji⟩ b
    else if hij : i < j then Z ⟨(j,i),hij⟩ b
    else k G (p i) b * (r i b - u i b ⬝ᵥ u i b / 2)
  refine ⟨w,by simp [w],fun i j hji b c => ?_⟩
  simpa only [w,dif_pos hji,dif_neg hji.not_gt] using hW ⟨(i,j),hji⟩ b c

end GS.Axes
