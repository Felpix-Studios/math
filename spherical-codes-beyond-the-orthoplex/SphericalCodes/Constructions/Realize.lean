import Mathlib

/-!
# Realizing two reciprocal centered matrices

A centered positive semidefinite matrix of order d + 1 fits in d dimensions.
A second matrix inverse to the first one on the centered subspace
then gives the other half of the code by taking linear combinations.
-/

noncomputable section

namespace SC.Constructions

open Matrix
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] {d : ℕ}

private lemma insert_coordinates {n : ℕ} (h : n ≤ d) :
    ∃ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d),
      ∀ x y, ⟪f x, f y⟫ = ⟪x, y⟫ := by
  refine ⟨fun x ↦ ∑ i, EuclideanSpace.single (Fin.castLE h i) (x i), fun x y ↦ ?_⟩
  rw [sum_inner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sum, Finset.sum_eq_single i]
  · simp [EuclideanSpace.inner_single_left, mul_comm]
  · intro j _ hji
    have hne : Fin.castLE h i ≠ Fin.castLE h j := fun hij ↦ hji (Fin.ext (congrArg (@Fin.val d) hij.symm))
    simp [EuclideanSpace.inner_single_left, hne]
  · simp

theorem realize_centered {X : Matrix ι ι ℝ}
    (hcard : Fintype.card ι = d + 1) (hX : X.PosSemidef)
    (hrow : ∀ i, ∑ j, X i j = 0) :
    ∃ f : ι → EuclideanSpace ℝ (Fin d), ∀ i j, ⟪f i, f j⟫ = X i j := by
  obtain ⟨n, A, hA⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX
  let u (i : ι) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun k ↦ A k i)
  have hu (i j : ι) : ⟪u i, u j⟫ = X i j := by
    rw [hA, Matrix.sum_apply]
    simp [u, EuclideanSpace.inner_toLp_toLp, dotProduct, vecMulVec_apply, mul_comm]
  have hsum : ∑ i, u i = 0 := by
    rw [← @inner_self_eq_zero ℝ, sum_inner]
    simp_rw [inner_sum, hu, hrow]
    simp
  let U := Submodule.span ℝ (Set.range u)
  have hdim : Module.finrank ℝ U ≤ d := by
    rw [← Nat.lt_succ_iff, Nat.succ_eq_add_one, ← hcard, ← not_le]
    have hi : Nonempty ι := Fintype.card_pos_iff.mp (by rw [hcard]; omega)
    intro hle
    have hli : LinearIndependent ℝ u := linearIndependent_iff_card_le_finrank_span.mpr hle
    have he := Fintype.linearIndependent_iff.mp hli (fun _ ↦ 1) (by simpa using hsum) hi.some
    exact one_ne_zero he
  let e := (stdOrthonormalBasis ℝ U).repr
  let v (i : ι) : U := ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩
  obtain ⟨g, hg⟩ := insert_coordinates hdim
  refine ⟨fun i ↦ g (e (v i)), fun i j ↦ ?_⟩
  rw [hg, e.inner_map_map]
  exact hu i j

theorem realize_reciprocal {X Y P : Matrix ι ι ℝ} {a : ℝ}
    (hcard : Fintype.card ι = d + 1) (hX : X.PosSemidef)
    (hrow : ∀ i, ∑ j, X i j = 0) (hY : Y.IsSymm)
    (hXY : X * Y = P) (hYP : Y * P = Y) (ha : 0 ≤ a) :
    ∃ f g : ι → EuclideanSpace ℝ (Fin d),
      (∀ i j, ⟪f i, f j⟫ = a * X i j) ∧
      (∀ i j, ⟪f i, g j⟫ = -(a * P i j)) ∧
      (∀ i j, ⟪g i, g j⟫ = a * Y i j) := by
  obtain ⟨u, hu⟩ := realize_centered hcard hX hrow
  let v (i : ι) := -∑ k, Y k i • u k
  have huv (i j : ι) : ⟪u i, v j⟫ = -P i j := by
    rw [← hXY, Matrix.mul_apply]
    simp [v, inner_sum, real_inner_smul_right, hu, mul_comm]
  have hvv (i j : ι) : ⟪v i, v j⟫ = Y i j := by
    nth_rw 1 [show v i = -∑ k, Y k i • u k from rfl]
    rw [inner_neg_left, sum_inner]
    simp_rw [real_inner_smul_left, huv, mul_neg, Finset.sum_neg_distrib, neg_neg]
    calc
      _ = (Yᵀ * P) i j := rfl
      _ = _ := by rw [hY.eq, hYP]
  refine ⟨fun i ↦ Real.sqrt a • u i, fun i ↦ Real.sqrt a • v i, ?_, ?_, ?_⟩ <;>
    intro i j <;>
    simp only [real_inner_smul_left, real_inner_smul_right, hu, huv, hvv,
      ← mul_assoc, Real.mul_self_sqrt ha, mul_neg]

end SC.Constructions
