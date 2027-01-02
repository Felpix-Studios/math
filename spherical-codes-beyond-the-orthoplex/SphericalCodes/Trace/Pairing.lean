import SphericalCodes.Kernel.Hilbert

/-!
# The Hilbert–Schmidt pairing

Polarization identifies the pairing with a limit of sums on equal interval
partitions. This gives the Cauchy–Schwarz bound and the adjoint identity
needed to move a finite projection between the two factors.
-/

noncomputable section
namespace SC.Kernel
open ContinuousLinearMap Filter
open scoped RealInnerProductSpace Topology

variable {A B C : Op}

theorem pairing_tendsto (hA : HS A) (hB : HS B) :
    Tendsto (fun n => ∑ i, ⟪star A (e n i),star B (e n i)⟫) atTop (𝓝 (pairing A B)) := by
  have h := (((hsSq_grid hA).add (hsSq_grid hB)).sub (hsSq_grid (hA.sub hB))).div_const 2
  refine h.congr fun n => ?_
  simp only [star_sub,sub_apply,norm_sub_sq_real, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem pairing_le (hA : HS A) (hB : HS B) : |pairing A B| ≤ hs A * hs B :=
  le_of_tendsto (pairing_tendsto hA hB).abs
    (Eventually.of_forall fun n => mixed_sum_le hA hB (e_orthonormal n))

theorem pairing_comm (A B : Op) : pairing A B = pairing B A := by
  rw [pairing,pairing,add_comm,← hsSq_neg (B - A),neg_sub]

theorem pairing_self (hA : HS A) : pairing A A = hsSq A := by
  apply tendsto_nhds_unique (pairing_tendsto hA hA)
  simp_rw [real_inner_self_eq_norm_sq]
  exact hsSq_grid hA

theorem pairing_sub (hA : HS A) (hB : HS B) (hC : HS C) :
    pairing (A - B) C = pairing A C - pairing B C := by
  apply tendsto_nhds_unique (pairing_tendsto (hA.sub hB) hC)
  simp only [star_sub,sub_apply,inner_sub_left,Finset.sum_sub_distrib]
  exact (pairing_tendsto hA hC).sub (pairing_tendsto hB hC)

theorem pairing_sub_right (hA : HS A) (hB : HS B) (hC : HS C) :
    pairing A (B - C) = pairing A B - pairing A C := by
  rw [pairing_comm, pairing_sub hB hC hA, pairing_comm B, pairing_comm C]

theorem pairing_mul_right (hA : HS A) (hB : HS B) (C : Op) :
    pairing (A * C) B = pairing A (B * star C) := by
  apply tendsto_nhds_unique (pairing_tendsto (hA.mul_right C) hB)
  have h := pairing_tendsto hA (hB.mul_right (star C))
  simp only [star_mul,star_star,mul_apply_eq_comp] at h ⊢
  simp only [star_eq_adjoint C,adjoint_inner_left] at h ⊢
  exact h

end SC.Kernel
