import SphericalCodes.Growth.Majorant
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Trace

/-!
# A rank bound for projected differences

The projection is taken on the kernel of the *fully* projected column
map. In the estimate against its matrix we keep a positive fraction of
the unprojected Gram. This absorbs the nonconstant weights.
-/

noncomputable section
namespace SC.Growth

open Finset Matrix Module Real
open scoped RealInnerProductSpace

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Projection onto the coefficient vectors giving a linear relation. -/
theorem kernel_projector (W : ι → E) (V : Submodule ℝ E)
    [FiniteDimensional ℝ V] (h : ∀ i, W i ∈ V) :
    ∃ (r : ℕ) (X : Matrix ι ι ℝ), Fintype.card ι ≤ finrank ℝ V + r ∧
      Projector X ∧ X.trace = r ∧ gram ℝ W * X = 0 := by
  classical
  let L : EuclideanSpace ℝ ι →ₗ[ℝ] E := {
    toFun := fun x => ∑ i, x i • W i
    map_add' := by intro x y; simp [add_smul, sum_add_distrib]
    map_smul' := by intro a x; simp [smul_sum, mul_smul] }
  let K := LinearMap.ker L
  let P := K.starProjection.toLinearMap
  let b := EuclideanSpace.basisFun ι ℝ
  let X := LinearMap.toMatrix b.toBasis b.toBasis P
  have hp : LinearMap.IsProj K P :=
    ⟨K.starProjection_apply_mem, fun _ hm => Submodule.starProjection_eq_self_iff.mpr hm⟩
  refine ⟨finrank ℝ K, X, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · have hr : LinearMap.range L ≤ V := by
      rintro _ ⟨x, rfl⟩
      exact Submodule.sum_mem V fun i _ => V.smul_mem (x i) (h i)
    rw [← finrank_euclideanSpace (𝕜 := ℝ), ← L.finrank_range_add_finrank_ker]
    exact Nat.add_le_add_right (Submodule.finrank_mono hr) _
  · exact (LinearMap.isHermitian_toMatrix_iff b).mpr K.starProjection_isSymmetric
  · have hid : P * P = P := LinearMap.ext fun x => hp.map_id _ (hp.map_mem x)
    exact (LinearMap.toMatrix_mul _ P P).symm.trans (congrArg _ hid)
  · exact (LinearMap.trace_eq_matrix_trace ℝ b.toBasis P).symm.trans hp.trace
  · ext i j
    have hcol : ∑ k, X k j • W k = 0 := by
      have h0 : L (P (b j)) = 0 := hp.map_mem _
      simpa only [X, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.coe_toBasis, b, EuclideanSpace.basisFun_repr, L,
        LinearMap.coe_mk, AddHom.coe_mk] using h0
    have hc := congrArg (fun v => ⟪W i, v⟫) hcol
    simpa only [inner_sum, real_inner_smul_right, inner_zero_right, mul_apply, gram_apply,
      Matrix.zero_apply, mul_comm] using hc

/-- Interpolate two real matrices. -/
def blend (a : ℝ) (A B : Matrix ι ι ℝ) : Matrix ι ι ℝ := (1 - a) • A + a • B

omit [Fintype ι] in
@[simp] lemma blend_apply (a : ℝ) (A B : Matrix ι ι ℝ) (i j : ι) :
    blend a A B i j = (1 - a) * A i j + a * B i j := rfl

private lemma weight_sq {a s M z x y : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hs : 0 < s) (hM : 0 ≤ M) (hM' : s * M ≤ a)
    (hz : 8 * s * z ^ 2 ≤ a ^ 2 * y) :
    s * ((1 + 2 * s * M) * x - 2 * z) ^ 2 ≤
      s * (1 + a) * (1 + 2 * a) ^ 2 * x ^ 2 + a * y := by
  let c := (1 + 2 * s * M) * x
  have hsq : c ^ 2 ≤ (1 + 2 * a) ^ 2 * x ^ 2 := by
    unfold c
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (by linarith) _) (sq_nonneg _)
  have h1 : a * (c - 2*z) ^ 2 ≤ a * (1+a) * c ^ 2 + 8 * z ^ 2 := by
    nlinarith only [sq_nonneg (a*c+2*z), mul_nonneg (sub_nonneg.mpr ha') (sq_nonneg z)]
  apply le_of_mul_le_mul_left _ ha
  change a * (s * (c - 2*z) ^ 2) ≤ _
  linarith only [mul_le_mul_of_nonneg_left h1 hs.le,
    mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ a * s * (1 + a)), hz]

/-- Coefficient in the semidefinite upper bound. -/
def ceiling (s a : ℝ) := s * (1 + a) * (1 + 2 * a) ^ 2

private lemma vec_test (x t : ι → ℝ) :
    star x ⬝ᵥ (vecMulVec t t *ᵥ x) = (∑ i, t i * x i) ^ 2 := by
  rw [vecMulVec_mulVec, dotProduct_smul]
  simp only [star_trivial, dotProduct_comm x t, sq]
  rfl

private lemma absorb {a b s M : ℝ} {v : E} {U : ι → E} {t : ι → ℝ}
    {K : Matrix ι ι ℝ} (hK : K.PosSemidef)
    (hs : 0 < s) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hM : 0 ≤ M) (hM' : s * M ≤ a) (hv : 8 * s * ‖v‖ ^ 2 ≤ a ^ 2)
    (ht : ∀ i, t i = (1 + 2 * s * M) - 2 * ⟪v, U i⟫) :
    (Matrix.of (fun _ _ : ι => ceiling s a) -
      (s • vecMulVec t t - blend b K (gram ℝ U))).PosSemidef := by
  have jc : Matrix.of (fun _ _ : ι => ceiling s a) =
      (ceiling s a) • vecMulVec (fun _ : ι => (1:ℝ)) (fun _ : ι => (1:ℝ)) := by
    ext
    simp [vecMulVec_apply]
  rw [jc]
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · apply IsHermitian.sub
    · exact (IsHermitian.ext (fun _ _ => by simp [vecMulVec_apply])).smul (by trivial)
    · apply IsHermitian.sub
      · exact (IsHermitian.ext (fun _ _ => by simp [vecMulVec_apply, mul_comm])).smul (by trivial)
      · exact (hK.isHermitian.smul (by trivial)).add
          ((isHermitian_gram ℝ U).smul (by trivial))
  intro x
  let y := ∑ i, x i • U i
  have hdot : ∑ i, t i * x i = (1 + 2 * s * M) * (∑ i, x i) - 2 * ⟪v, y⟫ := by
    simp only [ht, y, inner_sum, real_inner_smul_right, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hz : 8 * s * ⟪v, y⟫ ^ 2 ≤ a ^ 2 * ‖y‖ ^ 2 := by
    have hcs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v y) 2
    rw [sq_abs, mul_pow] at hcs
    apply (mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 8 * s)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hv (sq_nonneg _)
  have hw := weight_sq (x := ∑ i, x i) ha (hab.trans hb) hs hM hM' hz
  have hnn := mul_nonneg (sub_nonneg.mpr hb) (hK.dotProduct_mulVec_nonneg x)
  simp only [blend, sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add,
    dotProduct_smul, smul_eq_mul, vec_test, one_mul, hdot, star_dotProduct_gram_mulVec,
    real_inner_self_eq_norm_sq]
  unfold ceiling
  change 0 ≤ _ - (_ - (_ + b * ‖y‖ ^ 2))
  linarith only [hw, hnn, mul_le_mul_of_nonneg_right hab (sq_nonneg ‖y‖)]

private lemma blend_le {a x y u v : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hx : |x| ≤ u) (hy : |y| ≤ v) :
    |(1-a)*x + a*y| ≤ (1-a)*u + a*v := by
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg (sub_nonneg.mpr ha')]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ha'))
    (mul_le_mul_of_nonneg_left hy ha)

private lemma trace_to_rank {r h c a q x y : ℝ} (hr : 0 < r) (hh : h ≤ r)
    (ha : 0 ≤ a) (hq : 0 ≤ q)
    (hx : |x| ≤ q * √r + c * r) (hy : |y| ≤ q * √r + c * r)
    (heq : x = (1-a)*r + a*y) :
    ((1-a) - (1+a)*c) * √h ≤ (1+a)*q := by
  have h1 := (abs_le.mp hx).2
  have h2 := (abs_le.mp hy).1
  have h3 : ((1-a) - (1+a)*c) * √r ≤ (1+a)*q := by
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hr)
    rw [mul_assoc _ (√r), mul_self_sqrt hr.le]
    linarith only [h1, mul_le_mul_of_nonneg_left h2 ha, heq]
  rcases le_total 0 ((1-a) - (1+a)*c) with hpos|hneg
  · exact (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hh) hpos).trans h3
  · exact (mul_nonpos_of_nonpos_of_nonneg hneg (sqrt_nonneg _)).trans (by positivity)

/-- Finite version of the lower estimate in Proposition 10.1.
The count `h` can be any lower bound on the nullity obtained by
comparing the number of pairs with the dimension of `V`. -/
theorem weighted_rank {h : ℕ} {a s M δ : ℝ} {v : E} {t : ι → ℝ} {U W U₀ W₀ : ι → E}
    {V : Submodule ℝ E} [FiniteDimensional ℝ V]
    (hh : 1 ≤ h) (hd : finrank ℝ V + h ≤ Fintype.card ι) (hV : ∀ i, W₀ i ∈ V)
    (hs : 0 < s) (ha : 0 < a) (ha' : a ≤ 1)
    (hM : 0 ≤ M) (hM' : s * M ≤ a) (hv : 8 * s * ‖v‖ ^ 2 ≤ a ^ 2)
    (ht : ∀ i, t i = (1 + 2 * s * M) - 2 * ⟪v, U i⟫) (ht' : ∀ i, 1 ≤ t i)
    (he : ∀ i, ‖U i‖ ^ 2 ≤ δ) (he₀ : ∀ i, ‖U₀ i‖ ^ 2 ≤ ‖U i‖ ^ 2)
    (herr : ∀ i, |1 - ‖W i‖ ^ 2| ≤ δ) (herr₀ : ∀ i, |1 - ‖W₀ i‖ ^ 2| ≤ δ)
    (hoff : ∀ i j, i ≠ j → |⟪W i, W j⟫| ≤ s - ⟪U i, U j⟫)
    (hoff₀ : ∀ i j, i ≠ j → |⟪W₀ i, W₀ j⟫| ≤ s * t i * t j - ⟪U₀ i, U₀ j⟫) :
    ((1-a) - (1+a) * (2 * δ + 2 * √(ceiling s a * ∑ i, ‖U i‖ ^ 2))) * √h ≤
      (1+a) * (ceiling s a * Fintype.card ι) := by
  classical
  obtain ⟨r, X, hr, hX, htr, hzero⟩ := kernel_projector W₀ V hV
  have hhr : h ≤ r := by omega
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hh.trans hhr
  have hq : 0 < ceiling s a := by unfold ceiling; positivity
  let D₀ := 1 - gram ℝ W₀
  let D := 1 - gram ℝ W
  let c := 2 * δ + 2 * √(ceiling s a * ∑ i, ‖U i‖ ^ 2)
  have hbound (b : ℝ) (hab : a ≤ b) (hb : b ≤ 1) :
      |(blend b D₀ D * X).trace| ≤ ceiling s a * Fintype.card ι * √r + c * r := by
    have hbp := ha.le.trans hab
    have hbn := sub_nonneg.mpr hb
    have hH := absorb (posSemidef_gram ℝ U₀) hs ha hab hb hM hM' hv ht
    refine projection_trace hq hr' hX htr hH (fun i => sq_nonneg ‖U i‖) he ?_ ?_ ?_
    · intro i
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, blend_apply,
        gram_apply, real_inner_self_eq_norm_sq]
      linarith only [mul_le_mul_of_nonneg_left (he₀ i) hbn,
        mul_nonneg hs.le (mul_self_nonneg (t i))]
    · intro i
      simp only [blend_apply, D, D₀, Matrix.sub_apply, one_apply_eq,
        gram_apply, real_inner_self_eq_norm_sq]
      apply (blend_le hbp hb (herr₀ i) (herr i)).trans
      exact le_of_eq (by ring)
    · intro i j hij
      simp only [blend_apply, D, D₀, Matrix.sub_apply, one_apply_ne hij, zero_sub,
        Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, gram_apply]
      have h1 : |-⟪W₀ i, W₀ j⟫| ≤ s * t i * t j - ⟪U₀ i, U₀ j⟫ := by
        rw [abs_neg]; exact hoff₀ i j hij
      have h2 : |-⟪W i, W j⟫| ≤ s * t i * t j - ⟪U i, U j⟫ := by
        rw [abs_neg]
        apply (hoff i j hij).trans
        rw [mul_assoc]
        exact sub_le_sub (le_mul_of_one_le_right hs.le (one_le_mul_of_one_le_of_one_le
          (ht' i) (ht' j))) le_rfl
      apply (blend_le hbp hb h1 h2).trans
      exact le_of_eq (by ring)
  have h1 := hbound 1 ha' le_rfl
  simp only [blend, sub_self, zero_smul, one_smul, zero_add] at h1
  refine trace_to_rank (by linarith : (0:ℝ) < r) (by exact_mod_cast hhr : (h:ℝ) ≤ r)
    ha.le (by positivity) (hbound a le_rfl ha') h1 ?_
  have hid : D₀ * X = X := by simp [D₀, sub_mul, hzero]
  rw [blend, add_mul, Matrix.smul_mul, Matrix.smul_mul, hid, trace_add, trace_smul, trace_smul,
    htr, smul_eq_mul, smul_eq_mul]

end SC.Growth
