import GraphSphericity.Spectral.Basis
import GraphSphericity.Midpoint.Cut

/-! # Eigenvalues on either side of one

In the eigenbasis of the shift, compress to the coordinates with eigenvalue
strictly above one. On that block the rank-one term is positive definite.
Below one the same argument applies to the Gram term. A weighted cut then
forces the top eigenvalue to be at least two.
-/

noncomputable section
namespace GS.Spectral
open EndStatement GS.Odd Matrix Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} {s : ℝ} {x : ι → Space d}

omit [DecidableEq ι] in
lemma gram_rank (x : ι → Space d) : (gram ℝ x).rank ≤ d := by
  let V : Matrix (Fin d) ι ℝ := Matrix.of fun k i => x i k
  have h : gram ℝ x = Vᵀ * V := by
    ext i j
    simp [gram_apply,V,mul_apply,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm]
  rw [h]
  exact (rank_mul_le_right _ _).trans (by simpa using V.rank_le_card_height)

private lemma count_rank {M N U : Matrix ι ι ℝ} (hN : N.PosSemidef)
    {f g : ι → ℝ} (h : Uᵀ * (M-N) * U = diagonal f - diagonal g) :
    #{i | g i < f i} ≤ M.rank := by
  let e : {i // g i < f i} → ι := Subtype.val
  have ha : Uᵀ * M * U = diagonal (fun i => f i - g i) + Uᵀ * N * U := by
    rw [mul_sub,sub_mul,diagonal_sub] at h
    exact sub_eq_iff_eq_add.mp h
  have hp : ((Uᵀ * M * U).submatrix e e).PosDef := by
    rw [ha,submatrix_add,Pi.add_apply,Pi.add_apply,submatrix_diagonal _ e Subtype.val_injective]
    have hb : (Uᵀ * N * U).PosSemidef := hN.conjTranspose_mul_mul_same U
    exact (PosDef.diagonal (fun i => sub_pos.mpr i.property)).add_posSemidef (hb.submatrix e)
  rw [← Fintype.card_subtype (fun i => g i < f i),← rank_of_isUnit _ hp.isUnit]
  exact (rank_submatrix_le _ _ _).trans ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))

theorem counts (h : Code x s) (hs : 0 < s) (ht : s < 1) :
    #{i | 1 < (shift_h s x).eigenvalues i} ≤ 1 ∧
    #{i | (shift_h s x).eigenvalues i < 1} ≤ d := by
  let J := Matrix.of (fun _ _ : ι => (1 : ℝ))
  let U := basisMat (shift_h s x)
  have hJ : J.PosSemidef := by
    convert posSemidef_vecMulVec_self_star (fun _ : ι => (1 : ℝ)) using 1
    ext i j
    simp [J,vecMulVec]
  have hu := sub_pos.mpr ht
  have he : Uᵀ * ((s/(1-s)) • J - (1-s)⁻¹ • gram ℝ x) * U =
      diagonal (shift_h s x).eigenvalues - diagonal (fun _ => 1) := by
    rw [← basis_diag (shift_h s x),diagonal_one,
      show (s/(1-s)) • J - (1-s)⁻¹ • gram ℝ x = shift s x - 1 by rw [shift_eq h ht]; unfold J; abel,
      mul_sub,sub_mul,mul_one]
    unfold U
    rw [basis_left]
  constructor
  · refine (count_rank ((posSemidef_gram ℝ x).smul (inv_nonneg.mpr hu.le)) he).trans ?_
    rw [show (s/(1-s)) • J = vecMulVec (fun _ => s/(1-s)) (fun _ => 1) by ext i j; simp [J,vecMulVec]]
    exact rank_vecMulVec_le _ _
  · have hn := congrArg Neg.neg he
    rw [← Matrix.neg_mul,← Matrix.mul_neg,neg_sub,neg_sub] at hn
    have hb := count_rank (hJ.smul (div_pos hs hu).le) hn
    rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (inv_pos.mpr hu).ne')] at hb
    exact hb.trans (gram_rank _)

/-- A cut above the critical size would produce more independent columns
than the ambient dimension if every eigenvalue were below two. -/
theorem top_lower (h : Code x s) (hs : 0 < s) (ht : s < 1)
    (hn : Fintype.card ι = 2*d+1) {t : ℝ} (hb : ∀ i, (shift_h s x).eigenvalues i ≤ t) :
    2 ≤ t := by
  by_contra! hlt
  obtain ⟨u,hu,hcut⟩ := GS.Midpoint.cut _ (shift_h s x) (shift_nonneg h ht) (shift_diag s x)
    (rayleigh_le _ hb)
  rw [shift_submatrix _ _ u hu] at hcut
  have hy : Code (x ∘ u) s := ⟨fun i => h.1 _,fun _ _ hij => h.2 _ _ (hu.ne hij)⟩
  have hp : (gram ℝ (x ∘ u)).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_gram _ _) fun a ha => ?_
    rw [star_trivial]
    have hpos : 0 < a ⬝ᵥ a :=
      lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg (a i))
        (Ne.symm (mt dotProduct_self_eq_zero.mp ha))
    have hm := hcut a
    rw [shift_dot hy ht] at hm
    have ht' := sub_pos.mpr ht
    apply pos_of_mul_pos_right _ (inv_nonneg.mpr ht'.le)
    linarith only [hm,mul_pos (sub_pos.mpr hlt) hpos,
      mul_nonneg (div_pos hs ht').le (sq_nonneg (∑ i, a i))]
  have hr := gram_rank (x ∘ u)
  rw [rank_of_isUnit _ hp.isUnit,Fintype.card_fin] at hr
  omega

end GS.Spectral
