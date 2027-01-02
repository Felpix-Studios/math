import SphericalCodes.Pairing.Basic

/-! # The dimension and loss after removing the unpaired labels -/
noncomputable section
namespace SC.Projected
open EndStatement

variable {d n k m b : ℕ} {s δ : ℝ} {x : Fin n → Space d}
  {P : Pairing x δ m b} (Y : Projected P s)

/-- The same dimension for either parity of the excess. -/
theorem remaining (hn : n = 2*d+k) :
    Module.finrank ℝ Y.Rᗮ = m - (k+1)/2 := by
  have h := Y.R.finrank_add_finrank_orthogonal
  rw [Y.dim,finrank_euclideanSpace_fin] at h
  have := P.count
  omega

/-- In the regime of Lemma 5.1 this gives a uniform linear bound in δ. -/
theorem loss_le (h : Code x s) (hs : 0 ≤ s) (hsδ : s ≤ δ) (hb : b*s ≤ 1)
    (i : Fin m) : ‖Y.R.starProjection (P.W i)‖^2 ≤ 150 * δ := by
  linarith only [Y.loss i,P.center h i,P.xy i,mul_le_mul_of_nonneg_right hb hs,hsδ]

end SC.Projected
