import PaperStatements
import SphericalCodes.Antipodal.Minimum
import SphericalCodes.Capacity.ThreeCells
import SphericalCodes.Limit.Minimum

/-!
# The antipodal minimum on the unit interval

The two costs have the same defining conditions except for the
restriction that the mixed and center kernels vanish.
-/

noncomputable section
namespace SC.Interval
open Kernel
open PaperStatements.Interval (FeasibleCost)

private lemma unrestricted_minimum {h : ℕ} (hh : 1 ≤ h) :
    IsLeast {t : ℝ | FeasibleCost h t} (Fixed.kappa h) := by
  rw [show {t : ℝ | FeasibleCost h t} = Limit.costs h from Set.ext (Limit.feasible_iff h)]
  exact Limit.minimum h hh

theorem kappa_two : PaperStatements.KappaTwo :=
  ⟨Fixed.kappa 2,unrestricted_minimum (by decide),Capacity.kappa_two⟩

private lemma antipodal_cost (h : ℕ) (t : ℝ) :
    (∃ d, PaperStatements.Interval.Admissible h t d 0 0) ↔ t ∈ Antipodal.costs h := by
  have hz : integralOp 0 = 0 := (represents_op 0).unique_op represents_zero
  constructor
  · rintro ⟨d,hd⟩
    have hD := (Interval.admissible_iff h t d 0 0).mp hd
    rw [hz] at hD
    exact ⟨_,hD⟩
  · rintro ⟨D,hD⟩
    obtain ⟨d,hd,_⟩ := hD.bdD.hs.represents
    refine ⟨d,(Interval.admissible_iff h t d 0 0).mpr ?_⟩
    rwa [hz,(represents_op d).unique_op hd]

theorem antipodal_minimum : PaperStatements.AntipodalMinimum := by
  intro h hh
  obtain ⟨hle,he⟩ := Antipodal.comparison hh
  refine ⟨Fixed.kappa h,Antipodal.constant h,unrestricted_minimum hh,?_,
    Antipodal.limit hh,hle,he.trans (antipodal_cost h _).symm⟩
  rw [show {t : ℝ | ∃ d, PaperStatements.Interval.Admissible h t d 0 0} = Antipodal.costs h
    from Set.ext (antipodal_cost h)]
  exact Antipodal.minimum hh

end SC.Interval
