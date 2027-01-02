import SphericalCodes.Blocks.Inverse
import SphericalCodes.Blocks.Realization

/-! # The dimension criterion for paired representations -/

noncomputable section
namespace SC.Blocks
open Matrix Module

variable {ι : Type} [Fintype ι] {F K A T : Matrix ι ι ℝ}

lemma rank_block (F T : Matrix ι ι ℝ) :
    (fromBlocks F 0 0 T).rank = F.rank + T.rank := by
  let V := LinearMap.range (fromBlocks F 0 0 T).mulVecLin
  let W := LinearMap.range F.mulVecLin
  let Z := LinearMap.range T.mulVecLin
  let e := LinearEquiv.sumArrowLequivProdArrow ι ι ℝ ℝ
  have he (x : ι ⊕ ι → ℝ) : e (fromBlocks F 0 0 T *ᵥ x) =
      (F *ᵥ (x ∘ Sum.inl), T *ᵥ (x ∘ Sum.inr)) := by
    rw [fromBlocks_mulVec, zero_mulVec,zero_mulVec,add_zero,zero_add]
    rfl
  have h1 (x : V) : (e x.val).1 ∈ W ∧ (e x.val).2 ∈ Z := by
    obtain ⟨x, hx⟩ := x
    obtain ⟨y,rfl⟩ := hx
    change (e (fromBlocks F 0 0 T *ᵥ y)).1 ∈ W ∧ (e (fromBlocks F 0 0 T *ᵥ y)).2 ∈ Z
    rw [he]
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
  let L : V →ₗ[ℝ] W × Z := {
    toFun := fun x => (⟨(e x.val).1,(h1 x).1⟩,⟨(e x.val).2,(h1 x).2⟩)
    map_add' := by intro x y; rfl
    map_smul' := by intro a x; rfl }
  have hb : Function.Bijective L := by
    constructor
    · intro x y h
      apply Subtype.ext
      apply e.injective
      exact Prod.ext (congrArg (fun t : W × Z => t.1.val) h)
        (congrArg (fun t : W × Z => t.2.val) h)
    rintro ⟨⟨_,a,rfl⟩,⟨_,b,rfl⟩⟩
    let v := Sum.elim a b
    refine ⟨⟨_,v,rfl⟩,?_⟩
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst (he v))
    · exact Subtype.ext (congrArg Prod.snd (he v))
  exact (LinearEquiv.ofBijective L hb).finrank_eq.trans finrank_prod

lemma psd_block : (fromBlocks F 0 0 T).PosSemidef ↔ F.PosSemidef ∧ T.PosSemidef := by
  constructor
  · intro h
    exact ⟨h.submatrix Sum.inl,h.submatrix Sum.inr⟩
  rintro ⟨hF,hT⟩
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (hF.isHermitian.fromBlocks (by simp) hT.isHermitian) fun x => ?_
  rw [fromBlocks_mulVec, zero_mulVec,zero_mulVec,add_zero,zero_add]
  rw [dotProduct,Fintype.sum_sum_type]
  exact add_nonneg (hF.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
    (hT.dotProduct_mulVec_nonneg (x ∘ Sum.inr))

variable [DecidableEq ι]

lemma kernel_annihilation (hT : T.IsHermitian)
    (h : (fromBlocks K A Aᵀ T).PosSemidef) : A * nullProj hT = 0 := by
  ext i j
  let z := (nullProj hT).col j
  let y := Sum.elim (0 : ι → ℝ) z
  have hz : T *ᵥ z = 0 := by
    unfold z
    rw [← mulVec_single_one,mulVec_mulVec,mul_nullProj,zero_mulVec]
  have hy : fromBlocks K A Aᵀ T *ᵥ y = Sum.elim (A *ᵥ z) 0 := by
    rw [fromBlocks_mulVec]
    change Sum.elim (K *ᵥ 0 + A *ᵥ z) (Aᵀ *ᵥ 0 + T *ᵥ z) = _
    rw [mulVec_zero,mulVec_zero,hz,zero_add,zero_add]
  have h0 : star y ⬝ᵥ (fromBlocks K A Aᵀ T *ᵥ y) = 0 := by
    rw [hy,dotProduct,Fintype.sum_sum_type]
    simp [y]
  have h1 := (h.dotProduct_mulVec_zero_iff y).mp h0
  rw [hy] at h1
  exact congrFun h1 (.inl i)

lemma eliminate (hT : T.IsHermitian) (hA : A * nullProj hT = 0) :
    let U := fromBlocks 1 (-(A * pinv hT)) 0 1
    U * fromBlocks K A Aᵀ T * Uᵀ =
      fromBlocks (K - A * pinv hT * Aᵀ) 0 0 T := by
  have h1 : A * pinv hT * T = A := by
    rw [Matrix.mul_assoc,pinv_mul,mul_sub,hA,Matrix.mul_one,sub_zero]
  have h2 : T * (A * pinv hT)ᵀ = Aᵀ := by
    simpa only [transpose_mul,(isHermitian_iff_isSymm.mp hT).eq] using
      congrArg transpose h1
  dsimp only
  simp only [fromBlocks_transpose,transpose_neg,transpose_one,transpose_zero,
    fromBlocks_multiply,Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,
    zero_add,add_zero,Matrix.neg_mul,Matrix.mul_neg,h1,h2,add_neg_cancel,← sub_eq_add_neg,sub_zero]

theorem paired_iff (hT : T.IsHermitian) (h : ℕ) (hh : h ≤ Fintype.card ι) :
    Realized (Fintype.card ι - h) K A T ↔
      T.PosSemidef ∧ h ≤ (nullProj hT).rank ∧ A * nullProj hT = 0 ∧
      (K - A * pinv hT * Aᵀ).PosSemidef ∧
      (K - A * pinv hT * Aᵀ).rank ≤ (nullProj hT).rank - h := by
  rw [realized_iff]
  let U : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks 1 (-(A * pinv hT)) 0 1
  have hu : IsUnit U := isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one,isUnit_one⟩
  let M := fromBlocks K A Aᵀ T
  have hps : (U * M * Uᵀ).PosSemidef ↔ M.PosSemidef :=
    hu.posSemidef_star_right_conjugate_iff
  have hr : (U * M * Uᵀ).rank = M.rank := by
    rw [rank_mul_eq_left_of_isUnit_det _ _ (by rw [det_transpose]; exact hu.map detMonoidHom),
      rank_mul_eq_right_of_isUnit_det _ _ (hu.map detMonoidHom)]
  have hdim := rank_nullProj hT
  constructor
  · rintro ⟨hM,hbound⟩
    have hA := kernel_annihilation hT hM
    have h0 := hps.mpr hM
    have h1 := hr.trans_le hbound
    rw [eliminate hT hA, psd_block] at h0
    rw [eliminate hT hA, rank_block] at h1
    exact ⟨h0.2,by omega,hA,h0.1,by omega⟩
  rintro ⟨ht,hhr,hA,hf,hfr⟩
  refine ⟨hps.mp ?_,hr.ge.trans ?_⟩
  · rw [eliminate hT hA,psd_block]
    exact ⟨hf,ht⟩
  rw [eliminate hT hA,rank_block]
  omega

end SC.Blocks
