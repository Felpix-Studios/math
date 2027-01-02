import SphericalCodes.Reciprocal.Frobenius
import SphericalCodes.Rigidity.Theorems

/-! # Frobenius bounds for multiplication by a Gram matrix -/
noncomputable section
namespace SC.Reciprocal
open Matrix SC.Rigidity SC.Constructions Finset
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

lemma norm_avg [Nonempty ι] : ‖avg ι‖ = 1 := by
  have h : ‖avg ι‖ ^ 2 = 1 := by
    rw [frob_trace,avg_symm.eq,mul_avg_of_row avg_row]
    simp [Matrix.trace,Fintype.card_ne_zero]
  nlinarith [norm_nonneg (avg ι)]

omit [DecidableEq ι] in
lemma gram_symm (X : ι → V d) : (gram ℝ X).IsSymm :=
  isHermitian_iff_isSymm.mp (posSemidef_gram ℝ X).isHermitian

omit [DecidableEq ι] in
lemma gram_vec (X : ι → V d)
    (h : ∀ z, (∑ i, ⟪X i,z⟫^2) ≤ 4.01 * ⟪z,z⟫) (a : ι → ℝ) :
    (∑ i, ((gram ℝ X *ᵥ a) i)^2) ≤ 25 * ∑ i, (a i)^2 := by
  let z := ∑ i, a i • X i
  have hc := sum_mul_sq_le_sq_mul_sq univ a (fun i => ⟪X i,z⟫)
  have hz : (∑ i, a i * ⟪X i,z⟫) = ⟪z,z⟫ := by
    conv_rhs => lhs; unfold z
    simp only [sum_inner,real_inner_smul_left]
  rw [hz] at hc
  have he : ⟪z,z⟫ ≤ 4.01 * ∑ i, (a i)^2 := by
    rcases (real_inner_self_nonneg (x := z)).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    apply le_of_mul_le_mul_right _ h0
    linarith only [hc, mul_le_mul_of_nonneg_left (h z) (show 0 ≤ ∑ i, (a i)^2 by positivity)]
  have hi (i : ι) : (gram ℝ X *ᵥ a) i = ⟪X i,z⟫ := by
    simp only [mulVec,dotProduct,gram_apply,z,inner_sum,real_inner_smul_right]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  simp only [hi]
  linarith only [h z,he,show 0 ≤ ∑ i, (a i)^2 by positivity]

lemma gram_left (X : ι → V d)
    (h : ∀ z, (∑ i, ⟪X i,z⟫^2) ≤ 4.01 * ⟪z,z⟫) (A : Matrix ι ι ℝ) :
    ‖gram ℝ X * A‖ ≤ 5 * ‖A‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,frob_sq,frob_sq,sum_comm,sum_comm (f := fun i j => A i j ^ 2),
    show (5:ℝ)^2 = 25 by norm_num,mul_sum]
  exact sum_le_sum fun j _ => gram_vec X h (fun i => A i j)

lemma gram_right (X : ι → V d)
    (h : ∀ z, (∑ i, ⟪X i,z⟫^2) ≤ 4.01 * ⟪z,z⟫) (A : Matrix ι ι ℝ) :
    ‖A * gram ℝ X‖ ≤ 5 * ‖A‖ := by
  rw [← frobenius_norm_transpose,transpose_mul,(gram_symm X).eq]
  simpa only [frobenius_norm_transpose] using gram_left X h Aᵀ

lemma norm_cap (A : Matrix (Idx d) (Idx d) ℝ) {t : ℝ}
    (ht : ∀ i j, |A i j| ≤ t) : ‖A‖^2 ≤ t * mass A := by
  rw [frob_sq,mass,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← sq_abs,sq]
  exact mul_le_mul_of_nonneg_right (ht i j) (abs_nonneg _)

lemma norm_mass (A : Matrix (Idx d) (Idx d) ℝ) : ‖A‖ ≤ mass A := by
  have hn : 0 ≤ mass A := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have h (i j : Idx d) : |A i j| ≤ mass A :=
    (single_le_sum (f := fun k => |A i k|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans
      (single_le_sum (f := Rigidity.row A) (fun _ _ => row_nn _ _) (mem_univ i))
  apply le_of_sq_le_sq _ hn
  rw [sq (mass A)]
  exact norm_cap A h

end SC.Reciprocal
