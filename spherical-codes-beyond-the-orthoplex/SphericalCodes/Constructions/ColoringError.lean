import SphericalCodes.Reciprocal.FixedPoint

/-!
# Distance to the coloring fixed point

The Frobenius contraction on the radius-four ball has constant at most
49/50. Thus a candidate in this ball is within fifty times its residual
of the actual solution of the coloring equation.
-/

noncomputable section
namespace SC.Constructions
open Matrix SC.Spectral SC.Reciprocal
open scoped Matrix.Norms.Frobenius

variable {ι : Type} [Fintype ι] [DecidableEq ι] {E X Y : Matrix ι ι ℝ}

private lemma eig_sq_le (hx : X.IsHermitian) (hn : ‖X‖ ≤ 4) (i : ι) :
    hx.eigenvalues i ^ 2 ≤ 16 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [frob_trace,(isHermitian_iff_isSymm.mp hx).eq,trace_sq hx] at h
  exact (Finset.single_le_sum (f := fun j => hx.eigenvalues j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (by linarith only [h])

private lemma phi_ratio {x : ℝ} (hx : x^2 ≤ 16) :
    |x| ≤ 49/50 * (1 + φ x) := by
  have hp := φ_nn x
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  linarith only [φ_square x,hx]

private lemma phi_contract {x y : ℝ} (hx : x^2 ≤ 16) (hy : y^2 ≤ 16) :
    |φ x - φ y| ≤ 49/50 * |x-y| := by
  have he : (φ x - φ y) * ((1 + φ x) + (1 + φ y)) = (x-y) * (x+y) := by
    linarith only [φ_square x,φ_square y]
  have hp : 0 < (1 + φ x) + (1 + φ y) := by linarith [φ_nn x,φ_nn y]
  apply (mul_le_mul_iff_left₀ hp).mp
  conv_lhs => rhs; rw [← abs_of_pos hp]
  rw [← abs_mul,he,abs_mul,mul_comm (49/50:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (by linarith only [phi_ratio hx,phi_ratio hy])) (abs_nonneg _)

private lemma root_contract (hx : X.IsSymm) (hy : Y.IsSymm)
    (hn : ‖X‖ ≤ 4) (hm : ‖Y‖ ≤ 4) : ‖H X - H Y‖ ≤ 49/50 * ‖X-Y‖ := by
  let h := isHermitian_iff_isSymm.mpr hx
  let g := isHermitian_iff_isSymm.mpr hy
  have ht := mixed h g h.eigenvalues g.eigenvalues
  rw [spec_self,spec_self] at ht
  apply le_of_sq_le_sq _ (by positivity)
  rw [H_spec h,H_spec g,mixed,mul_pow,ht,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_pow,← mul_assoc]
  apply sq_le_sq.mpr
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (show (0:ℝ)<49/50 by norm_num)]
  exact mul_le_mul_of_nonneg_right
    (phi_contract (eig_sq_le h hn i) (eig_sq_le g hm j)) (abs_nonneg _)

/-- A quantitative form of uniqueness for Proposition 4.3. -/
theorem coloring_error [Nonempty ι] (p : Coloring E) (hx : X.IsSymm) (he : X = step E X)
    (hy : Y.IsSymm) (hm : ‖Y‖ ≤ 4) : ‖X - Y‖ ≤ 50 * ‖step E Y - Y‖ := by
  have hn : ‖X‖ ≤ 4 := by
    have h := p.step_le X
    rw [← he] at h
    have ht : (H X).trace ≤ 2 := by
      linarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,S_norm hx]
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [root_norm hx,trace_frob (H_psd hx),ht,
      pow_le_pow_left₀ (H_psd hx).trace_nonneg ht 2]
  have h := (p.step_dist X Y).trans (root_contract hx hy hn hm)
  rw [← he] at h
  linarith only [h,norm_sub_le_norm_sub_add_norm_sub X (step E Y) Y]

end SC.Constructions
