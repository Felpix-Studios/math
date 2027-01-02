import SphericalCodes.Kernel.Defs

/-!
# Hilbert–Schmidt estimates

The trace is defined using arbitrary finite orthonormal families. Parseval on
the span of their images and Bessel on the original family show that the
adjoint has the same Hilbert–Schmidt norm.
-/

noncomputable section
namespace SC.Kernel
open ContinuousLinearMap Module
open scoped RealInnerProductSpace

variable {A B : Op} {c : ℝ} {n : ℕ} {u : Fin n → H}

theorem traces_zero_mem (B : Op) : 0 ∈ traces B := by
  refine ⟨0, Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, ?_⟩
  simp

theorem trace_le (hB : BddAbove (traces B)) (hu : Orthonormal ℝ u) :
    ∑ i, ⟪u i,B (u i)⟫ ≤ tr B :=
  le_csSup hB ⟨n, u, hu, rfl⟩

theorem tr_nonneg (hB : BddAbove (traces B)) : 0 ≤ tr B :=
  le_csSup hB (traces_zero_mem B)

theorem hsSq_nonneg (hA : HS A) : 0 ≤ hsSq A := tr_nonneg hA

theorem hs_nonneg (A : Op) : 0 ≤ hs A := Real.sqrt_nonneg _

theorem hs_sq (hA : HS A) : hs A ^ 2 = hsSq A := Real.sq_sqrt (hsSq_nonneg hA)

theorem inner_star_mul (A B : Op) (x : H) :
    ⟪x,(A * star B) x⟫ = ⟪star A x,star B x⟫ := by
  rw [mul_apply_eq_comp, star_eq_adjoint A, adjoint_inner_left]

theorem inner_mul_star_self (A : Op) (x : H) :
    ⟪x,(A * star A) x⟫ = ‖star A x‖ ^ 2 := by
  rw [inner_star_mul, real_inner_self_eq_norm_sq]

theorem sum_norm_star_le (hA : HS A) (hu : Orthonormal ℝ u) :
    ∑ i, ‖star A (u i)‖ ^ 2 ≤ hsSq A := by
  simpa only [inner_mul_star_self, hsSq] using trace_le hA hu

theorem hs_of_bound (h : ∀ {n : ℕ} (u : Fin n → H), Orthonormal ℝ u →
    ∑ i, ‖star A (u i)‖ ^ 2 ≤ c) : HS A ∧ hsSq A ≤ c := by
  have hb : c ∈ upperBounds (traces (A * star A)) := by
    rintro _ ⟨n, u, hu, rfl⟩
    simpa only [inner_mul_star_self] using h u hu
  exact ⟨⟨c,hb⟩, csSup_le ⟨_,traces_zero_mem _⟩ hb⟩

theorem ortho_coe_basis (V : Submodule ℝ H) [FiniteDimensional ℝ V] :
    Orthonormal ℝ (fun i => (stdOrthonormalBasis ℝ V i : H)) := by
  have ho := (stdOrthonormalBasis ℝ V).orthonormal
  exact ⟨fun i => ho.norm_eq_one i, fun _ _ h => ho.inner_eq_zero h⟩

theorem sum_norm_le_range (A : Op) (hu : Orthonormal ℝ u)
    (V : Submodule ℝ H) [FiniteDimensional ℝ V] (hv : ∀ i, A (u i) ∈ V) :
    ∑ i, ‖A (u i)‖ ^ 2 ≤ ∑ j, ‖star A (stdOrthonormalBasis ℝ V j)‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ V
  calc
    _ = ∑ i, ∑ j, ⟪u i, star A (b j)⟫ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [star_eq_adjoint,adjoint_inner_right]
      exact (b.sum_sq_inner_left ⟨A (u i), hv i⟩).symm
    _ ≤ _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ => ?_
      simpa only [Real.norm_eq_abs,sq_abs] using
        hu.sum_inner_products_le (s := Finset.univ) (star A (b j))

private theorem hs_star_aux (hA : HS A) : HS (star A) ∧ hsSq (star A) ≤ hsSq A := by
  apply hs_of_bound
  intro n u hu
  rw [star_star]
  let V := Submodule.span ℝ (Set.range fun i => A (u i))
  let _ : FiniteDimensional ℝ V := Module.Finite.span_of_finite ℝ (Set.finite_range _)
  exact (sum_norm_le_range A hu V fun i => Submodule.subset_span ⟨i,rfl⟩).trans
    (sum_norm_star_le hA (ortho_coe_basis V))

theorem HS.star (hA : HS A) : HS (star A) := (hs_star_aux hA).1

theorem hsSq_star (hA : HS A) : hsSq (star A) = hsSq A :=
  le_antisymm (hs_star_aux hA).2 (by simpa only [star_star] using (hs_star_aux hA.star).2)

theorem hs_star (hA : HS A) : hs (star A) = hs A := by rw [hs, hs, hsSq_star hA]

theorem sum_norm_le (hA : HS A) (hu : Orthonormal ℝ u) :
    ∑ i, ‖A (u i)‖ ^ 2 ≤ hsSq A := by
  simpa only [star_star, hsSq_star hA] using sum_norm_star_le hA.star hu

theorem op_norm_star (A : Op) : ‖star A‖ = ‖A‖ := by
  rw [star_eq_adjoint, ContinuousLinearMap.adjoint.norm_map]

private theorem finrank_hs_aux (hA : FinRank A) :
    HS (star A) ∧ hsSq (star A) ≤ rank A * ‖A‖ ^ 2 := by
  let V := LinearMap.range A.toLinearMap
  let _ : FiniteDimensional ℝ V := hA
  apply hs_of_bound
  intro n u hu
  rw [star_star]
  refine (sum_norm_le_range A hu V fun i => ⟨u i,rfl⟩).trans ?_
  calc
    _ ≤ ∑ _ : Fin (finrank ℝ V), ‖A‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      simpa only [op_norm_star, (ortho_coe_basis V).norm_eq_one, mul_one] using
        (star A).le_opNorm (stdOrthonormalBasis ℝ V i : H)
    _ = _ := by simp [rank,V]

theorem FinRank.hs (hA : FinRank A) : HS A := by
  simpa only [star_star] using (finrank_hs_aux hA).1.star

theorem hsSq_le_rank (hA : FinRank A) : hsSq A ≤ rank A * ‖A‖ ^ 2 := by
  rw [← hsSq_star hA.hs]
  exact (finrank_hs_aux hA).2

theorem mixed_sum_le (hA : HS A) (hB : HS B) (hu : Orthonormal ℝ u) :
    |∑ i, ⟪star A (u i),star B (u i)⟫| ≤ hs A * hs B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => abs_real_inner_le_norm _ _).trans ?_
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  exact mul_le_mul (Real.sqrt_le_sqrt (sum_norm_star_le hA hu))
    (Real.sqrt_le_sqrt (sum_norm_star_le hB hu)) (Real.sqrt_nonneg _) (hs_nonneg _)

private theorem hs_add_aux (hA : HS A) (hB : HS B) :
    HS (A + B) ∧ hsSq (A + B) ≤ (hs A + hs B) ^ 2 := by
  apply hs_of_bound
  intro n u hu
  simp only [star_add, add_apply, norm_add_sq_real,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [add_sq, hs_sq hA, hs_sq hB]
  exact add_le_add (add_le_add (sum_norm_star_le hA hu)
    (by rw [mul_assoc]; gcongr; exact (le_abs_self _).trans (mixed_sum_le hA hB hu)))
    (sum_norm_star_le hB hu)

theorem HS.add (hA : HS A) (hB : HS B) : HS (A + B) := (hs_add_aux hA hB).1

theorem hs_add_le (hA : HS A) (hB : HS B) : hs (A + B) ≤ hs A + hs B :=
  Real.sqrt_le_iff.mpr ⟨add_nonneg (hs_nonneg _) (hs_nonneg _), (hs_add_aux hA hB).2⟩

private theorem hs_smul_aux (hA : HS A) (r : ℝ) :
    HS (r • A) ∧ hsSq (r • A) ≤ r ^ 2 * hsSq A := by
  apply hs_of_bound
  intro n u hu
  simp only [star_smul, star_trivial, smul_apply, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_norm_star_le hA hu) (sq_nonneg _)

theorem HS.smul (hA : HS A) (r : ℝ) : HS (r • A) := (hs_smul_aux hA r).1

theorem hs_smul_le (hA : HS A) (r : ℝ) : hs (r • A) ≤ |r| * hs A := by
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (abs_nonneg _) (hs_nonneg _), ?_⟩
  rw [mul_pow, sq_abs, hs_sq hA]
  exact (hs_smul_aux hA r).2

theorem HS.neg (hA : HS A) : HS (-A) := by simpa using hA.smul (-1)

theorem HS.sub (hA : HS A) (hB : HS B) : HS (A - B) := by
  rw [sub_eq_add_neg]
  exact hA.add hB.neg

theorem hsSq_neg (A : Op) : hsSq (-A) = hsSq A := by
  simp only [hsSq, star_neg, neg_mul_neg]

theorem hs_neg (A : Op) : hs (-A) = hs A := by rw [hs,hs,hsSq_neg]

theorem hs_sub_le (hA : HS A) (hB : HS B) : hs (A - B) ≤ hs A + hs B := by
  rw [sub_eq_add_neg, ← hs_neg B]
  exact hs_add_le hA hB.neg

private theorem hs_mul_aux (hA : HS A) (B : Op) :
    HS (A * B) ∧ hsSq (A * B) ≤ hsSq A * ‖B‖ ^ 2 := by
  apply hs_of_bound
  intro n u hu
  rw [mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_norm_star_le hA hu) (sq_nonneg _))
  rw [Finset.mul_sum,star_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_apply_eq_comp, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  simpa only [op_norm_star] using (star B).le_opNorm (star A (u i))

theorem HS.mul_right (hA : HS A) (B : Op) : HS (A * B) := (hs_mul_aux hA B).1

theorem HS.mul_left (hA : HS A) (B : Op) : HS (B * A) := by
  simpa only [star_mul,star_star] using (hA.star.mul_right (Star.star B)).star

theorem hsSq_mul_le_right (hA : HS A) (B : Op) :
    hsSq (A * B) ≤ hsSq A * ‖B‖ ^ 2 := (hs_mul_aux hA B).2

theorem hsSq_mul_le_left (A : Op) (hB : HS B) :
    hsSq (A * B) ≤ ‖A‖ ^ 2 * hsSq B := by
  rw [← hsSq_star (hB.mul_left A), star_mul, mul_comm]
  simpa only [hsSq_star hB,op_norm_star] using hsSq_mul_le_right hB.star (star A)

theorem hs_mul_le_right (hA : HS A) (B : Op) : hs (A * B) ≤ hs A * ‖B‖ := by
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (hs_nonneg _) (norm_nonneg _), ?_⟩
  rw [mul_pow, hs_sq hA]
  exact hsSq_mul_le_right hA B

theorem hs_mul_le_left (A : Op) (hB : HS B) : hs (A * B) ≤ ‖A‖ * hs B := by
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (norm_nonneg _) (hs_nonneg _), ?_⟩
  rw [mul_pow, hs_sq hB]
  exact hsSq_mul_le_left A hB

end SC.Kernel
