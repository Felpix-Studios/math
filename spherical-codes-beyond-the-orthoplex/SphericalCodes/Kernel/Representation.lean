import SphericalCodes.Kernel.Represent
import SphericalCodes.Kernel.Square

/-! # From square-integrable kernels to Hilbert–Schmidt operators

Riesz representation produces the operator. The two Bessel inequalities
on finite rectangles give the Hilbert–Schmidt isometry.
-/

noncomputable section
namespace SC.Kernel
open ContinuousLinearMap Filter
open scoped RealInnerProductSpace Topology

private def sectionMap (b : Square) (g : H) : H →ₗ[ℝ] ℝ where
  toFun f := ⟪tensor f g,b⟫
  map_add' f f' := by
    have he : tensor (f+f') g = tensor f g + tensor f' g := by
      apply tensor_ext
      intro x y
      rw [inner_add_right,tensor_inner,tensor_inner,tensor_inner,inner_add_right,add_mul]
    rw [he,inner_add_left]
  map_smul' r f := by
    have he : tensor (r • f) g = r • tensor f g := by
      apply tensor_ext
      intro x y
      rw [real_inner_smul_right,tensor_inner,tensor_inner,real_inner_smul_right,mul_assoc]
    rw [he,real_inner_smul_left]
    rfl

private def sectionCLM (b : Square) (g : H) : H →L[ℝ] ℝ :=
  (sectionMap b g).mkContinuous (‖b‖ * ‖g‖) fun f =>
    (norm_inner_le_norm (𝕜 := ℝ) (tensor f g) b).trans_eq (by rw [tensor_norm]; ring)

private def image (b : Square) (g : H) : H :=
  (InnerProductSpace.toDual ℝ H).symm (sectionCLM b g)

private lemma image_pair (b : Square) (g f : H) :
    ⟪f,image b g⟫ = ⟪tensor f g,b⟫ := by
  rw [real_inner_comm,image,InnerProductSpace.toDual_symm_apply]
  rfl

private def integralMap (b : Square) : H →ₗ[ℝ] H where
  toFun g := image b g
  map_add' g g' := by
    apply ext_inner_left ℝ
    intro f
    have he : tensor f (g+g') = tensor f g + tensor f g' := by
      apply tensor_ext
      intro x y
      rw [inner_add_right,tensor_inner,tensor_inner,tensor_inner,inner_add_right,mul_add]
    rw [inner_add_right,image_pair,image_pair,image_pair,he,inner_add_left]
  map_smul' r g := by
    apply ext_inner_left ℝ
    intro f
    have he : tensor f (r • g) = r • tensor f g := by
      apply tensor_ext
      intro x y
      rw [real_inner_smul_right,tensor_inner,tensor_inner,real_inner_smul_right,mul_left_comm]
    simp only [RingHom.id_apply,real_inner_smul_right,image_pair,he,real_inner_smul_left]

def integralOp (b : Square) : Op :=
  (integralMap b).mkContinuous ‖b‖ (by
    intro g
    change ‖image b g‖ ≤ _
    by_cases h : image b g = 0
    · rw [h,norm_zero]; positivity
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr h)
    rw [← sq,← real_inner_self_eq_norm_sq,image_pair]
    exact ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans_eq
      (by rw [tensor_norm]; ring))

theorem represents_op (b : Square) : Represents (integralOp b) b :=
  fun f g => image_pair b g f

theorem representable (b : Square) : ∃ B : Op, Represents B b := ⟨_,represents_op b⟩

variable {B : Op} {b : Square}

private lemma bessel (hb : Represents B b) {k : ℕ} {u : Fin k → H} (hu : Orthonormal ℝ u) :
    ∑ i, ‖star B (u i)‖^2 ≤ ‖b‖^2 := by
  have ht : Tendsto (fun n => ∑ i, ‖P n (star B (u i))‖^2) atTop
      (𝓝 (∑ i, ‖star B (u i)‖^2)) :=
    tendsto_finsetSum _ fun _ _ => (P_tendsto _).norm.pow 2
  apply le_of_tendsto ht
  apply Eventually.of_forall
  intro n
  let v := fun p : Fin k × Fin n => tensor (u p.1) (e n p.2)
  have ho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    rintro ⟨i,j⟩ ⟨l,r⟩
    by_cases hi : i = l <;> by_cases hj : j = r <;>
      simp [v,tensor_inner,orthonormal_iff_ite.mp hu,orthonormal_iff_ite.mp (e_orthonormal n),hi,hj,tensor_norm,hu.norm_eq_one,(e_orthonormal n).norm_eq_one]
  have h := ho.sum_inner_products_le (s := Finset.univ) b
  simp only [P_norm_sq,star_eq_adjoint,adjoint_inner_right]
  simpa only [v,Fintype.sum_prod_type,Real.norm_eq_abs,sq_abs,← hb _ _,
    real_inner_comm (u _)] using h

theorem Represents.hs (hb : Represents B b) : HS B :=
  (hs_of_bound (c := ‖b‖^2) (fun _ hu => bessel hb hu)).1

theorem Represents.hsSq_eq (hb : Represents B b) : hsSq B = ‖b‖^2 := by
  refine le_antisymm (hs_of_bound (fun _ hu => bessel hb hu)).2 ?_
  apply le_of_tendsto ((squareGrid_tendsto b).norm.pow 2)
  apply Eventually.of_forall
  intro n
  rw [squareGrid_norm]
  refine le_trans ?_ (sum_norm_star_le hb.hs (e_orthonormal n))
  refine Finset.sum_le_sum fun i _ => ?_
  have h := pow_le_pow_left₀ (norm_nonneg _) (P_norm_le n (star B (e n i))) 2
  rw [P_norm_sq] at h
  simp only [← hb _ _,star_eq_adjoint,adjoint_inner_right,real_inner_comm (e n i)] at h ⊢
  exact h

theorem Represents.norm (hb : Represents B b) : SC.Kernel.hs B = ‖b‖ := by
  rw [SC.Kernel.hs,hb.hsSq_eq,Real.sqrt_sq (norm_nonneg _)]

end SC.Kernel
