import SphericalCodes.First.Converse

/-! # Order comparisons for commuting real operators -/
noncomputable section
namespace SC.First
open SC.Kernel ContinuousLinearMap
open scoped RealInnerProductSpace
variable {A B X Y : Op}

/-- A product of commuting positive operators is positive. Apply
the square-root construction to I+tB and test for each t ≥ 0. -/
lemma product_pos (ha : A.IsPositive) (hb : B.IsPositive) (hc : A*B = B*A) :
    (A*B).IsPositive := by
  have hp (t : ℝ) (ht : 0 ≤ t) : (A + t • (A*B)).IsPositive := by
    obtain ⟨Z,hz,_⟩ := root_exists (pos_scale hb ht)
    have hcomm : (1+Z) * A = A * (1+Z) := by
      have h := hz.comm (show A * (t • B) = (t • B) * A by
        rw [smul_mul_assoc,mul_smul_comm,hc])
      rw [add_mul,mul_add,one_mul,mul_one,h]
    have h := pos_conj ha (1+Z)
    rwa [hz.is_sqrt.1.isSelfAdjoint.star_eq,hcomm,mul_assoc,hz.is_sqrt.2,mul_add,mul_one,
      mul_smul_comm] at h
  refine pos_iff.mpr ⟨by rw [star_mul,ha.isSelfAdjoint.star_eq,hb.isSelfAdjoint.star_eq,hc],?_⟩
  intro x
  by_contra! h
  have hx : 0 < -⟪(A*B) x,x⟫ := by linarith
  have ht := (hp ((⟪A x,x⟫ + 1) / -⟪(A*B) x,x⟫)
    (div_nonneg (by linarith [ha.inner_nonneg_left x]) hx.le)).inner_nonneg_left x
  rw [add_apply,smul_apply,inner_add_left,real_inner_smul_left] at ht
  linarith only [ht,div_mul_cancel₀ (⟪A x,x⟫+1) hx.ne']

lemma pos_cancel (hb : B.IsPositive) (hc : A*B = B*A) (h : (A*(1+B)).IsPositive) :
    A.IsPositive := by
  obtain ⟨W,hl,hr,hs⟩ := inverse_exists hb
  have hw : W.IsPositive := by
    have hp := pos_conj (isPositive_one.add hb) W
    rwa [hs,hr,one_mul] at hp
  have ha : A*(1+B) = (1+B)*A := by rw [mul_add,add_mul,one_mul,mul_one,hc]
  have hcomm : (A*(1+B))*W = W*(A*(1+B)) := by
    rw [mul_assoc A,hl,mul_one,ha,← mul_assoc,hr,one_mul]
  have ht := product_pos h hw hcomm
  rwa [mul_assoc,hl,mul_one] at ht

lemma root_compare (hx : X.IsPositive) (hy : Y.IsPositive) (hc : X*Y = Y*X)
    (h : (X*X+X+X - (Y*Y+Y+Y)).IsPositive) : (X-Y).IsPositive := by
  let B := (1/2:ℝ) • (X+Y)
  have hb : B.IsPositive := pos_scale (hx.add hy) (by norm_num)
  apply pos_cancel hb
  · rw [show B = (1/2:ℝ) • (X+Y) from rfl,smul_mul_assoc,mul_smul_comm]
    congr 1
    rw [sub_mul,mul_add,mul_add,add_mul,mul_sub,mul_sub,hc]
    abel
  · have he : (X-Y)*(1+B) = (1/2:ℝ) • (X*X+X+X - (Y*Y+Y+Y)) := by
      rw [show B = (1/2:ℝ) • (X+Y) from rfl,mul_add,mul_one,mul_smul_comm,
        sub_mul,mul_add,mul_add,hc]
      module
    rw [he]
    exact pos_scale h (by norm_num)

end SC.First
