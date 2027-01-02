import GraphSphericity.Loss.Theorems

/-! # The dimensions forced by the odd code bound and by projection -/

noncomputable section
namespace GS.Core
open EndStatement
open scoped RealInnerProductSpace

/-- If there were more than 2d labels, any 2d+1 would violate the odd bound. -/
theorem code_dimension {d q : ℕ} (x : Fin q → Space d) (hu : ∀ i, ⟪x i,x i⟫ = 1)
    (hp : ∀ i j, i ≠ j → ⟪x i,x j⟫ < 1 / (q:ℝ)) : (q+1)/2 ≤ d := by
  by_contra! h
  have hq : 2*d+1 ≤ q := by omega
  by_cases hd : d = 0
  · subst d
    let i : Fin q := ⟨0,by omega⟩
    have hz := hu i
    simp [show x i = 0 by ext j; exact Fin.elim0 j] at hz
  obtain ⟨e⟩ : Nonempty (Fin (2*d+1) ↪ Fin q) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hq)
  apply GS.Loss.odd (d := d) (by omega) (x ∘ e)
  refine ⟨fun i => hu (e i),fun i j hij => ?_⟩
  exact (hp _ _ (e.injective.ne hij)).le.trans
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hq))

theorem projection_dimension {p q D : ℕ} (hq : 0 < q) (h : q ≤ p + 1)
    (hp : Projection p q D) : p + (q+1)/2 ≤ D + 1 := by
  obtain ⟨x,hu,hx⟩ := hp
  have hb : 1 / ((p:ℝ)+1) ≤ 1 / (q:ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)
  have hd := code_dimension x hu fun i j hij => (hx i j hij).trans_le hb
  omega

end GS.Core
