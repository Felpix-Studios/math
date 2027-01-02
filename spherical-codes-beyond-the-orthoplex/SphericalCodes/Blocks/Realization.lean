import SphericalCodes.Core.Minimum
import SphericalCodes.Spectral.Spectrum

/-! # Real Gram matrices of bounded rank -/

noncomputable section
namespace SC.Blocks
open EndStatement Matrix Spectral Finset
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] {d : ℕ}

/-- Realize a positive semidefinite matrix in as many coordinates as its
rank requires. Only the nonzero eigenvalues contribute coordinates. -/
lemma gram_realization {G : Matrix ι ι ℝ} (hG : G.PosSemidef) (hr : G.rank ≤ d) :
    ∃ v : ι → Space d, gram ℝ v = G := by
  classical
  let e := hG.isHermitian.eigenvalues
  let B := basisMat hG.isHermitian
  let J := {i : ι // e i ≠ 0}
  have hc : Fintype.card J ≤ d := by
    rw [hG.isHermitian.rank_eq_card_non_zero_eigs] at hr
    exact hr
  let ι' : J → Fin d := fun j => Fin.castLE hc (Fintype.equivFin J j)
  have hi : Function.Injective ι' := (Fin.castLE_injective hc).comp (Fintype.equivFin J).injective
  let a (i : ι) (k : J) := Real.sqrt (e k.val) * B i k.val
  let v (i : ι) : Space d := ∑ k : J, EuclideanSpace.single (ι' k) (a i k)
  have h1 (i j : ι) : ⟪v i, v j⟫ = ∑ k : J, B i k.val * e k.val * B j k.val := by
    unfold v
    rw [sum_inner]
    refine sum_congr rfl fun k _ => ?_
    rw [inner_sum,sum_eq_single k]
    · simp [EuclideanSpace.inner_single_left,a]
      have he : 0 ≤ e k.val := hG.eigenvalues_nonneg _
      linear_combination B i k.val * B j k.val * Real.sq_sqrt he
    · intro l _ hl
      have hne := hi.ne hl.symm
      simp [EuclideanSpace.inner_single_left,hne]
    · simp
  refine ⟨v,?_⟩
  ext i j
  rw [gram_apply,h1]
  have h2 := Fintype.sum_subtype_add_sum_subtype (fun k => e k ≠ 0)
    (fun k => B i k * e k * B j k)
  have h3 : (∑ k : {k // ¬ e k ≠ 0}, B i k.val * e k.val * B j k.val) = 0 := by
    exact sum_eq_zero fun k _ => by simp [not_not.mp k.property]
  rw [h3,add_zero] at h2
  refine h2.trans ?_
  have h4 : G = B * diagonal e * Bᵀ := diag_basis hG.isHermitian
  conv_rhs => rw [h4]
  rw [mul_apply]
  simp only [mul_diagonal,transpose_apply]

lemma gram_iff {G : Matrix ι ι ℝ} :
    (∃ v : ι → Space d, gram ℝ v = G) ↔ G.PosSemidef ∧ G.rank ≤ d := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨posSemidef_gram _ _,gram_rank_le _⟩
  rintro ⟨hp,hr⟩
  exact gram_realization hp hr

/-- The two families of columns, with the mixed block in the indicated order. -/
def Realized (d : ℕ) (K A T : Matrix ι ι ℝ) : Prop :=
  ∃ U W : ι → Space d, gram ℝ U = K ∧ (∀ i j, ⟪U i,W j⟫ = A i j) ∧ gram ℝ W = T

lemma realized_iff {K A T : Matrix ι ι ℝ} :
    Realized d K A T ↔ (fromBlocks K A Aᵀ T).PosSemidef ∧ (fromBlocks K A Aᵀ T).rank ≤ d := by
  rw [← gram_iff]
  constructor
  · rintro ⟨U,W,rfl,hA,rfl⟩
    refine ⟨Sum.elim U W, ?_⟩
    ext (i|i) (j|j) <;> simp only [gram_apply,Sum.elim_inl,Sum.elim_inr,fromBlocks_apply₁₁,
      fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,transpose_apply,hA]
    rw [real_inner_comm,hA]
  rintro ⟨v,hv⟩
  refine ⟨v ∘ Sum.inl,v ∘ Sum.inr,?_,?_,?_⟩
  · exact congrArg (fun M => (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).submatrix Sum.inl Sum.inl) hv
  · exact fun i j => congrArg (fun M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ => M (.inl i) (.inr j)) hv
  · exact congrArg (fun M => (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).submatrix Sum.inr Sum.inr) hv

end SC.Blocks
