import SphericalCodes.Recovery.Recover
import SphericalCodes.Fixed.Limits

/-! # Every admissible cost bounds the paired limit -/

namespace SC.Kernel

theorem Admissible.kappa_le {h : ℕ} {c : ℝ} {D A K : Op}
    (ha : Admissible h c D A K) : Fixed.kappa h ≤ c := by
  by_contra! hh
  obtain ⟨b,hb,hb'⟩ := exists_between hh
  obtain ⟨_,T,_⟩ := Recovery.table ha (sub_pos.mpr hb)
  have hu := Fixed.kappa_le (add_nonneg ha.nonneg (sub_nonneg.mpr hb.le)) ⟨T⟩
  linarith

end SC.Kernel
