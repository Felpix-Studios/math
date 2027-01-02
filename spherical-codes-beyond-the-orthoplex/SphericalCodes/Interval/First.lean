import SphericalCodes.Interval.FirstSigns
import SphericalCodes.Interval.FirstParameter
import SphericalCodes.First.CellValues
import SphericalCodes.First.Radial

/-! # The first minimum and finite equality on the interval -/

noncomputable section
namespace SC.Interval
open Kernel First

theorem theorem_7_1 : PaperStatements.Theorem_7_1 := by
  constructor
  · constructor
    · refine ⟨tensor one one,(0:Square),(0:Square),(admissible_iff ..).mpr ?_⟩
      rw [← (represents_tensor one one).unique_op (represents_op _),
        ← represents_zero.unique_op (represents_op _)]
      exact antipodal
    · rintro c ⟨d,a,k,h⟩
      exact cost_lower ((admissible_iff ..).mp h)
  intro d a k
  refine (admissible_iff 1 1 d a k).trans (first_iff.trans ?_)
  have hd := represents_op d
  have ha := represents_op a
  have hk := represents_op k
  constructor
  · rintro ⟨u,V,p,hD,hA,hK⟩
    obtain ⟨ε,hε,hu,he⟩ := sign_representative u
    obtain ⟨⟨v,hv,_⟩,⟨h,hh,_⟩⟩ := p.kernels
    refine ⟨ε,v,h,hε,hu,(reciprocal_iff hv h).mpr ⟨p,hh⟩,?_,
      (orientation_iff he hd ha hk hv).mp ⟨hD,hA⟩⟩
    rw [hK] at hk
    exact hk.unique (hh.smul _)
  · rintro ⟨ε,v,h,hε,hu,p,rfl,hda⟩
    obtain ⟨u,he⟩ := sign_of_measurable hε hu
    have hv := represents_op v
    obtain ⟨hp,hh⟩ := (reciprocal_iff hv h).mp p
    obtain ⟨hD,hA⟩ := (orientation_iff he hd ha hk hv).mpr hda
    exact ⟨u,_,hp,hD,hA,hk.unique_op (hh.smul _)⟩

theorem corollary_7_2 : PaperStatements.Corollary_7_2 := by
  intro v h p m hm
  have hv := represents_op v
  obtain ⟨hp,hh⟩ := (reciprocal_iff hv h).mp p
  have hk : Represents (center (integralOp v)) ((1/2:ℝ) • h) := hh.smul _
  dsimp only
  rw [trace_eq hk]
  exact cell_values hp hv hk hm

end SC.Interval
