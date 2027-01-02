import SphericalCodes.Kernel.Trace

/-!
# Hilbert–Schmidt approximation and compactness

A bound on rectangle averages controls the L² norm of every row of
a compression, hence the Hilbert–Schmidt norm. Orthogonal projection
on either side gives a Pythagorean identity for the approximation error.
-/

noncomputable section
namespace SC.Kernel
open ContinuousLinearMap Filter
open scoped RealInnerProductSpace Topology

variable {A B : Op}

lemma norm_le_hs (hA : HS A) : ‖A‖ ≤ hs A := by
  apply opNorm_le_bound _ (hs_nonneg A)
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hp := norm_pos_iff.mpr hx
  let u : Fin 1 → H := fun _ => ‖x‖⁻¹ • x
  have ho : Orthonormal ℝ u := by
    refine ⟨fun i => ?_,fun i j hij => (hij (Subsingleton.elim _ _)).elim⟩
    simp [u,norm_smul,hp.ne']
  have h : (‖A x‖ / ‖x‖)^2 ≤ hsSq A := by
    simpa [u,norm_smul,Real.norm_of_nonneg hp.le,div_eq_inv_mul] using sum_norm_le hA ho
  exact (div_le_iff₀ hp).mp (Real.le_sqrt_of_sq_le h)

lemma hsSq_grid (hA : HS A) :
    Tendsto (fun n => ∑ i, ‖star A (e n i)‖^2) atTop (𝓝 (hsSq A)) := by
  have hp : (A * star A).IsPositive := isPositive_self_comp_adjoint A
  simpa only [inner_mul_star_self,hsSq] using tr_tendsto hp hA

lemma hsSq_columns (hA : HS A) :
    Tendsto (fun n => ∑ i, ‖A (e n i)‖^2) atTop (𝓝 (hsSq A)) := by
  simpa only [star_star,hsSq_star hA] using hsSq_grid hA.star

lemma hsSq_project_left (A : Op) (n : ℕ) :
    hsSq (P n * A) = ∑ i, ‖star A (e n i)‖^2 := by
  rw [hsSq,star_mul,P_star,← mul_assoc,mul_assoc (P n) A]
  have hp : (A * star A).IsPositive := isPositive_self_comp_adjoint A
  rw [(tr_compress hp n).2]
  simp only [inner_mul_star_self]

lemma hsSq_error_left (hA : HS A) (n : ℕ) :
    hsSq (P n * A - A) = hsSq A - hsSq (P n * A) := by
  apply tendsto_nhds_unique (hsSq_columns ((hA.mul_left _).sub hA))
  refine ((hsSq_columns hA).sub (hsSq_columns (hA.mul_left (P n)))).congr' ?_
  apply Eventually.of_forall
  intro m
  dsimp only
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sub_apply,mul_apply_eq_comp,norm_sub_rev,sub_P_norm_sq]

theorem HS.strong_left (hA : HS A) : Strong (fun n => P n * A) A := by
  have ht := (tendsto_const_nhds (x := hsSq A)).sub (hsSq_grid hA)
  simpa only [Strong,hs,hsSq_error_left hA,hsSq_project_left,sub_self,Real.sqrt_zero]
    using ht.sqrt

theorem HS.strong_right (hA : HS A) : Strong (fun n => A * P n) A := by
  have ht := hA.star.strong_left
  refine Tendsto.congr' ?_ ht
  apply Eventually.of_forall
  intro n
  dsimp only
  rw [← hs_star ((hA.mul_right (P n)).sub hA),star_sub,star_mul,P_star]

theorem HS.strong (hA : HS A) : Strong (fun n => P n * A * P n) A := by
  have ht : Tendsto (fun n => hs (P n * A - A) + hs (A * P n - A)) atTop (𝓝 0) := by
    simpa using (show Tendsto _ _ _ from hA.strong_left).add hA.strong_right
  refine squeeze_zero (fun n => hs_nonneg _) (fun n => ?_) ht
  have he : P n * A * P n - A = (P n * A - A) * P n + (A * P n - A) := by
    rw [sub_mul]; abel
  rw [he]
  have hs := (hA.mul_left (P n)).sub hA
  refine (hs_add_le (hs.mul_right _) ((hA.mul_right _).sub hA)).trans ?_
  exact add_le_add_left ((hs_mul_le_right hs _).trans
    (mul_le_of_le_one_right (hs_nonneg _) (norm_P_le n))) _

lemma Strong.op {U : ℕ → Op} (hu : Strong U A) (ha : HS A)
    (hf : ∀ᶠ n in atTop, HS (U n)) : Tendsto U atTop (𝓝 A) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (hf.mono fun _ h => norm_le_hs (h.sub ha)) hu

lemma HS.compact (hA : HS A) : IsCompactOperator A := by
  have h : ∀ n, IsCompactOperator (P n * A * P n) := by
    intro n
    rw [← lift_compress]
    exact (isCompactOperator_of_locallyCompactSpace_rng (embed n)).comp_clm
      ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (compress n A)) ∘L (embed n).adjoint)
  exact isCompactOperator_of_tendsto (hA.strong.op hA
    (Eventually.of_forall fun n => (hA.mul_left _).mul_right _)) (Eventually.of_forall h)

lemma Bound.row {c : ℝ} (hb : Bound B c) {n : ℕ} (i : Fin n) :
    ‖star B (e n i)‖^2 ≤ c^2/n := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  apply le_of_tendsto ((P_tendsto (star B (e n i))).norm.pow 2)
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  rw [P_norm_sq]
  have h (j : Fin m) : ⟪e m j, star B (e n i)⟫ ^ 2 ≤ c^2/n/m := by
    rw [star_eq_adjoint,adjoint_inner_right,real_inner_comm]
    have hu := hb.1 _ _ (e_nonneg i) (e_nonneg j)
    have hl := hb.2 _ _ (e_nonneg i) (e_nonneg j)
    rw [neg_apply,inner_neg_right] at hl
    have hs := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨neg_le.mp hl,hu⟩) 2
    simpa only [sq_abs,e_one,mul_pow,inv_pow,Real.sq_sqrt hn.le,Real.sq_sqrt hm'.le,
      div_eq_mul_inv] using hs
  refine (Finset.sum_le_sum (s := Finset.univ) fun j _ => h j).trans ?_
  simp [mul_div_cancel₀ _ hm'.ne']

theorem Bound.hsSq_le {c : ℝ} (hb : Bound B c) : HS B ∧ hsSq B ≤ c^2 := by
  have hp : (B * star B).IsPositive := isPositive_self_comp_adjoint B
  refine tr_bdd hp ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  simp only [inner_mul_star_self]
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => hb.row (n := n) i).trans ?_
  simp [mul_div_cancel₀ _ hn'.ne']

theorem Bounded.hs (hb : Bounded B) : HS B := by
  obtain ⟨_,_,h⟩ := hb
  exact h.hsSq_le.1

end SC.Kernel
