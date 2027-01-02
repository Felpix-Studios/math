import PaperStatements
import SphericalCodes.Capacity.Jump
import SphericalCodes.Capacity.Profile

/-! # Capacity at bounded and growing excess -/

noncomputable section
namespace SC.Capacity
open Filter EndStatement Fixed PaperStatements
open scoped Topology

theorem corollary_12_1 : Corollary_12_1 := by
  refine ⟨fun _ hd _ hs ht _ => le_excess_iff_rho hd hs ht, ?_, exact_jump⟩
  intro κ hκ s c hs hc hne
  have he (h : ℕ) (hh : 1 ≤ h) : κ h = kappa h :=
    tendsto_nhds_unique (hκ h hh) (paired SC.approx_exists hh).2
  have hj : jump κ c = jump kappa c := by
    unfold jump
    congr 2
    ext h
    by_cases hh : 1 ≤ h <;> simp [hh, he h]
  rw [hj]
  exact bounded_jump s c hs hc (fun h hh => by rw [← he h hh]; exact hne h hh)

theorem corollary_12_2 (prime_supply : Affine.PrimeSupply) : Corollary_12_2 :=
  ⟨inverse_slow prime_supply, profile prime_supply, below prime_supply, critical prime_supply,
    above prime_supply, boundary_zero, fun _ => boundary_gt, fun _ => boundary_cube,
    fun _ => boundary_error⟩

theorem theorems (prime_supply : Affine.PrimeSupply) : Corollary_12_1 ∧ Corollary_12_2 :=
  ⟨corollary_12_1, corollary_12_2 prime_supply⟩

end SC.Capacity
