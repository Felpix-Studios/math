import SphericalCodes.First.Pointwise
import SphericalCodes.Interval.Bridge

/-! # The positive square root and the almost-everywhere cap -/

noncomputable section
namespace SC.Interval
open Kernel First
open PaperStatements.Interval (Reciprocal)

variable {V X : Op} {v h : Square}

/-- The square root commutes with its square, hence with the canonical
correction. The sum of the two positive roots dominates the identity. -/
private lemma correction_eq (hs : star V = V)
    (hp : (1+X).IsPositive) (he : (1+X)*(1+X) = 1 + V*V) : X = correction V := by
  have hr := correction_root hs
  have hx : X*X + X + X = V*V := by
    apply add_left_cancel (a := (1:Op))
    rw [← he]
    noncomm_ring
  have hc : X * correction V = correction V * X := hr.comm (by rw [← hx]; noncomm_ring)
  apply (add_unit (hp.add hr.pos)).mul_left_cancel
  rw [← sub_eq_zero,← mul_sub]
  rw [show (1 + (1+X + correction V)) * (X-correction V) =
      (X*X + X + X) - (correction V * correction V + correction V + correction V) +
        (correction V * X - X * correction V) by noncomm_ring,
    hc,hx,hr.square,sub_self,sub_self,add_zero]

theorem reciprocal_iff (hv : Represents V v) (h : Square) :
    Reciprocal v h ↔ Parameter V ∧ Represents (correction V) h := by
  constructor
  · rintro ⟨hb,hs,hcap,W,X,hW,hX,ho,hp,he⟩
    obtain rfl := (acts_eq hv W).mp hW
    have hs' := hv.symmetric.mpr hs
    obtain rfl := correction_eq hs' hp he
    have hh : Represents (correction W) h := by
      rw [(Limit.acts_iff ..).mp hX]
      exact represents_op h
    obtain ⟨hu,hl⟩ := (cap_iff_ae hv hh).mpr hcap
    exact ⟨⟨hv.bounded.mpr hb,hs',ho,hu,hl⟩,hh⟩
  · rintro ⟨p,hh⟩
    exact ⟨hv.bounded.mp p.bounded,hv.symmetric.mp p.sym,p.cap_ae hv hh,
      V,correction V,hv.apply_ae,hh.apply_ae,p.centered,(correction_root p.sym).is_sqrt⟩

end SC.Interval
