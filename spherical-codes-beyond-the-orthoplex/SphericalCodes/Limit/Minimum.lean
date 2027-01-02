import SphericalCodes.Limit.Theorems
import SphericalCodes.Interval.Bridge

/-! # The minimum with explicit integral operators and nullspaces -/

noncomputable section
namespace SC.Limit
open Kernel
open PaperStatements.Interval (FeasibleCost)

theorem feasible_iff (h : ℕ) (c : ℝ) : FeasibleCost h c ↔ c ∈ costs h := by
  rw [kernel_costs]
  exact exists_congr fun d => exists_congr fun a => exists_congr fun k =>
    (Interval.admissible_iff h c d a k).trans (kernel_iff h c d a k)

theorem minimum_and_limits : PaperStatements.Theorem_6_1_minimum := by
  intro h hh
  refine ⟨Fixed.kappa h,?_,common_limits hh⟩
  rw [show {t : ℝ | FeasibleCost h t} = costs h from Set.ext (feasible_iff h)]
  exact minimum h hh

end SC.Limit
