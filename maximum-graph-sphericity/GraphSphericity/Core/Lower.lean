import GraphSphericity.Core.Dimension
import GraphSphericity.Core.Strict
import GraphSphericity.Lorentz.Projection
import PaperStatements

/-! # The balanced complete bipartite lower bound -/

namespace GS.Core
open EndStatement

theorem formula (N : ℕ) (h : 2 ≤ N) : N/2 - 1 + ((N+1)/2+1)/2 = bound N := by
  unfold bound
  omega

/-- Both orderings of the balanced parts satisfy q ≤ p+1. Whichever
part the projection removes gives the required dimension. -/
theorem lower : PaperStatements.Lower := by
  intro N hN d h
  by_cases hd : d = 0
  · subst d
    obtain ⟨x,hx,_⟩ := h
    let i : Fin (N/2) := ⟨0,by omega⟩
    let j : Fin ((N+1)/2) := ⟨0,by omega⟩
    exact False.elim ((hx.ne (show Sum.inl i ≠ Sum.inr j by simp))
      (by ext k; exact Fin.elim0 k))
  rw [← formula N hN]
  by_contra! hsmall
  have ha : 0 < N/2 := by omega
  have hb : 0 < (N+1)/2 := by omega
  have hn : d+3 ≤ N/2 + (N+1)/2 := by omega
  rcases Lorentz.projection ha hb hn (strict_iff.mpr h) with hp | hp
  · have := projection_dimension hb (by omega) hp
    omega
  · have := projection_dimension ha (by omega) hp
    omega

end GS.Core
