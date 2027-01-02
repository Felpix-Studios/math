import SphericalCodes.Kernel.Density
import SphericalCodes.Kernel.Lift
import SphericalCodes.Trace.Basic
import SphericalCodes.Recovery.Realize

/-!
# Computing the positive trace on cell indicators

For a positive step operator, factor its finite coefficient matrix.
Bessel's inequality bounds the sum on any orthonormal system by the
sum on the cell indicators. Compressing an arbitrary positive operator
and taking limits then recovers the supremum over all finite systems.
-/

noncomputable section
namespace SC.Kernel
open ContinuousLinearMap Filter
open scoped RealInnerProductSpace Topology MatrixOrder Matrix

lemma compress_pos {B : Op} (hp : B.IsPositive) (m : ℕ) : (compress m B).PosSemidef :=
  SC.Recovery.form_pos hp (e m)

lemma lift_coefficient {m : ℕ} (B : Mat m) (i j : Fin m) :
    ⟪e m i,lift B (e m j)⟫ = B i j := by
  exact congrArg (fun C : Mat m => C i j) (compress_lift B)

private lemma step_bessel {m k : ℕ} (B : Mat m) {u : Fin k → H}
    (hu : Orthonormal ℝ u) :
    ∑ i, ‖star (lift B) (u i)‖ ^ 2 ≤ ∑ j, ‖lift B (e m j)‖ ^ 2 := by
  have h (x : H) : P m (star (lift B) x) = star (lift B) x := by
    rw [← lift_transpose,← mul_apply_eq_comp,P_lift]
  calc
    _ = ∑ i, ∑ j, ⟪u i,lift B (e m j)⟫ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← h (u i),P_norm_sq]
      simp_rw [star_eq_adjoint,adjoint_inner_right,real_inner_comm (u i)]
    _ ≤ _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ => ?_
      simpa only [Real.norm_eq_abs,sq_abs] using
        hu.sum_inner_products_le (s := Finset.univ) (lift B (e m j))

lemma hsSq_lift {m : ℕ} (B : Mat m) : hsSq (lift B) = ∑ i, ∑ j, B i j ^ 2 := by
  have hn (i : Fin m) : ‖lift B (e m i)‖ ^ 2 = ∑ j, B j i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,lift_e,(e_orthonormal m).inner_sum]
    simp [sq]
  rw [Finset.sum_comm,← Finset.sum_congr rfl (fun i _ => hn i)]
  exact le_antisymm (hs_of_bound (fun _ hu => step_bessel B hu)).2
    (sum_norm_le (lift_fin B).hs (e_orthonormal m))

lemma tr_lift {m : ℕ} {B : Mat m} (hp : B.PosSemidef) :
    BddAbove (traces (lift B)) ∧ tr (lift B) = B.trace := by
  let C := CFC.sqrt B
  have hs : Cᵀ = C := (Matrix.isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian).eq
  have he : C * Cᵀ = B := by rw [hs]; exact CFC.sqrt_mul_sqrt_self B hp.nonneg
  have hd : lift C * star (lift C) = lift B := by rw [← lift_transpose,← lift_mul,he]
  constructor
  · rw [← hd]
    exact (lift_fin C).hs
  rw [← hd,← hsSq,hsSq_lift]
  conv_rhs => rw [← he]
  simp [Matrix.trace,Matrix.mul_apply,sq]

lemma tr_compress {B : Op} (hp : B.IsPositive) (n : ℕ) :
    BddAbove (traces (P n * B * P n)) ∧
    tr (P n * B * P n) = ∑ i, ⟪e n i,B (e n i)⟫ := by
  rw [← lift_compress]
  exact tr_lift (compress_pos hp n)

lemma compress_lower {B : Op} (hp : B.IsPositive) {k : ℕ} {u : Fin k → H}
    (hu : Orthonormal ℝ u) (n : ℕ) :
    ∑ i, ⟪P n (u i), B (P n (u i))⟫ ≤ ∑ j, ⟪e n j,B (e n j)⟫ := by
  rw [← (tr_compress hp n).2]
  simpa only [mul_apply_eq_comp,← P_inner n] using trace_le (tr_compress hp n).1 hu

lemma compress_converges (B : Op) {k : ℕ} (u : Fin k → H) :
    Tendsto (fun n => ∑ i, ⟪P n (u i),B (P n (u i))⟫) atTop
      (𝓝 (∑ i, ⟪u i,B (u i)⟫)) :=
  tendsto_finsetSum _ fun _ _ => (P_tendsto _).inner
    (B.continuous.continuousAt.tendsto.comp (P_tendsto _))

lemma tr_bdd {B : Op} (hp : B.IsPositive) {c : ℝ}
    (h : ∀ᶠ n in atTop, ∑ i, ⟪e n i,B (e n i)⟫ ≤ c) :
    BddAbove (traces B) ∧ tr B ≤ c := by
  have hb : c ∈ upperBounds (traces B) := by
    rintro _ ⟨k,u,hu,rfl⟩
    exact le_of_tendsto (compress_converges B u) (h.mono fun n hn =>
      (compress_lower hp hu n).trans hn)
  exact ⟨⟨c,hb⟩,csSup_le ⟨_,traces_zero_mem B⟩ hb⟩

theorem tr_tendsto {B : Op} (hp : B.IsPositive) (ht : BddAbove (traces B)) :
    Tendsto (fun n => ∑ i, ⟪e n i,B (e n i)⟫) atTop (𝓝 (tr B)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨_,⟨k,u,hu,rfl⟩,h⟩ := exists_lt_of_lt_csSup ⟨_,traces_zero_mem B⟩ ha
    filter_upwards [(compress_converges B u).eventually_const_lt h] with n hn
    exact hn.trans_le (compress_lower hp hu n)
  · exact fun _ ha => Eventually.of_forall fun n => (trace_le ht (e_orthonormal n)).trans_lt ha

end SC.Kernel
