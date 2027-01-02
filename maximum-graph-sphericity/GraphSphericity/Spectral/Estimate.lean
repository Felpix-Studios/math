import GraphSphericity.Spectral.Quartic

/-! # The spectral upper bound in Section 4 -/

noncomputable section
namespace GS.Spectral
open EndStatement GS.Odd

/-- Any putative counterexample to the odd bound has dimension at least six.
Its shifted Gram matrix obeys the quartic trace bound used in the row estimates. -/
theorem estimate {d : ℕ} {x : Fin (2*d+1) → Space d}
    (hd : 1 ≤ d) (h : Code x (ceiling d)) :
    6 ≤ d ∧ 0 < param d ∧ param d ≤ 1/12 ∧
      quartic (param d) (shift (ceiling d) x) ≤ E d (param d) := by
  obtain ⟨_,_,_,_,hm,hq⟩ := moments hd h (Fintype.card_fin _)
  obtain ⟨h6,hp⟩ := hm.dimension hd
  exact ⟨h6,param_pos hd,hp,hq.trans_le (hm.quartic_bound (param_pos hd) hp (param_eq hd))⟩

end GS.Spectral
