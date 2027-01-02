import EndStatement
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! # The two centered simplices of an equality code

The cross block alone determines affine independence. In dimension one
less than the order, each family then spans the space, so testing against
the other family also determines the centroid and the duality formula.
-/

noncomputable section
namespace SC.Reciprocal
open EndStatement Finset
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
variable {X Y : ι → Space d} {C D : Matrix ι ι ℝ}

structure CenteredSimplex (X : ι → Space d) : Prop where
  sum_eq_zero : ∑ i, X i = 0
  independent : AffineIndependent ℝ X
  affine_span : affineSpan ℝ (Set.range X) = ⊤
  span : Submodule.span ℝ (Set.range X) = ⊤

omit [Fintype ι] [DecidableEq ι] in
private lemma test_family (hs : Submodule.span ℝ (Set.range Y) = ⊤) {x y : Space d}
    (h : ∀ i, ⟪x,Y i⟫ = ⟪y,Y i⟫) : x = y := by
  apply ext_inner_right ℝ
  intro z
  have hz : z ∈ Submodule.span ℝ (Set.range Y) := by rw [hs]; exact Submodule.mem_top
  induction hz using Submodule.span_induction with
  | mem z hz => obtain ⟨i,rfl⟩ := hz; exact h i
  | zero => simp
  | add u v _ _ hu hv => rw [inner_add_right,inner_add_right,hu,hv]
  | smul a u _ hu => rw [real_inner_smul_right,real_inner_smul_right,hu]

private lemma spanning {s w : ℝ} (hw : w ≠ 0) (hd : Fintype.card ι = d+1)
    (h : ∀ i j, ⟪X i,Y j⟫ = s - w * (if i = j then 1 else 0)) :
    AffineIndependent ℝ X ∧ affineSpan ℝ (Set.range X) = ⊤ ∧
      Submodule.span ℝ (Set.range X) = ⊤ := by
  have hi : AffineIndependent ℝ X := by
    apply affineIndependent_iff.mpr
    intro t a ha hz j hj
    have ht := congrArg (fun z => ⟪z,Y j⟫) hz
    simp only [sum_inner,real_inner_smul_left,h,mul_sub,mul_ite,mul_one,mul_zero,
      sum_sub_distrib,sum_ite_eq',hj,if_true,← sum_mul,ha,zero_mul,inner_zero_left,
      zero_sub,neg_eq_zero] at ht
    exact (mul_eq_zero.mp ht).resolve_right hw
  have hs := hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    (by simpa [Space] using hd)
  refine ⟨hi,hs,eq_top_iff.mpr fun z _ => affineSpan_subset_span ?_⟩
  rw [hs]
  exact AffineSubspace.mem_top ℝ (Space d) z

private lemma cross_entries (h : EqualityGram X Y C D) :
    let m : ℝ := Fintype.card ι
    let w := m/(m+1)
    (∀ i j, ⟪X i,Y j⟫ = w * (1/m) - w * (if i = j then 1 else 0)) ∧
    (∀ i j, ⟪Y i,X j⟫ = w * (1/m) - w * (if i = j then 1 else 0)) := by
  refine ⟨fun i j => by rw [h.2.2,mul_sub],fun i j => ?_⟩
  rw [real_inner_comm,h.2.2,mul_sub]
  simp only [eq_comm (a := j)]

private lemma centered_of_cross {w : ℝ} (hs : Submodule.span ℝ (Set.range Y) = ⊤)
    (hm : 0 < (Fintype.card ι:ℝ))
    (h : ∀ i j, ⟪X i,Y j⟫ = w * (1/(Fintype.card ι:ℝ)) - w * (if i = j then 1 else 0)) :
    ∑ i, X i = 0 := by
  apply test_family hs
  intro i
  simp only [sum_inner,inner_zero_left,h,mul_ite,mul_one,mul_zero,sum_sub_distrib,
    sum_ite_eq',mem_univ,if_true,sum_const,card_univ,nsmul_eq_mul]
  rw [mul_left_comm,mul_one_div_cancel hm.ne',mul_one,sub_self]

/-- The two families in the equality Gram matrix are centered affine
bases. This applies in particular to every stochastic pair. -/
theorem simplices (hd : Fintype.card ι = d+1) (h : EqualityGram X Y C D) :
    CenteredSimplex X ∧ CenteredSimplex Y := by
  let m : ℝ := Fintype.card ι
  let w := m/(m+1)
  have hm : 0 < m := by unfold m; rw [hd]; positivity
  have hw : w ≠ 0 := ne_of_gt (by unfold w; positivity)
  obtain ⟨hxy,hyx⟩ := cross_entries h
  obtain ⟨ix,ax,sx⟩ := spanning hw hd hxy
  obtain ⟨iy,ay,sy⟩ := spanning hw hd hyx
  exact ⟨⟨centered_of_cross sy hm hxy,ix,ax,sx⟩,⟨centered_of_cross sx hm hyx,iy,ay,sy⟩⟩

private lemma reconstruct {s w : ℝ} (hy : CenteredSimplex Y)
    (h : ∀ i j, ⟪X i,Y j⟫ = s - w * (if i = j then 1 else 0)) (z : Space d) :
    (∑ i, ⟪z,Y i⟫ • X i) = (-w) • z := by
  apply test_family hy.span
  intro j
  simp only [sum_inner,real_inner_smul_left,h,mul_sub,mul_ite,mul_one,mul_zero,
    sum_sub_distrib,sum_ite_eq',mem_univ,if_true,← sum_mul,← inner_sum,hy.sum_eq_zero,
    inner_zero_right,zero_mul,zero_sub,neg_mul]
  rw [mul_comm w]

/-- The two vertex families reconstruct every vector in either order,
with the same negative scale. -/
theorem simplex_duality (hd : Fintype.card ι = d+1) (h : EqualityGram X Y C D) (z : Space d) :
    let m : ℝ := Fintype.card ι
    (∑ i, ⟪z,Y i⟫ • X i) = (-(m/(m+1))) • z ∧
    (∑ i, ⟪z,X i⟫ • Y i) = (-(m/(m+1))) • z := by
  obtain ⟨hx,hy⟩ := simplices hd h
  obtain ⟨hxy,hyx⟩ := cross_entries h
  exact ⟨reconstruct hy hxy z,reconstruct hx hyx z⟩

private lemma opposite_facet (hx : CenteredSimplex X) (i : ι) (y z : Space d)
    (hy : ∀ j, j ≠ i → ⟪y,X j⟫ = 1) :
    (∀ j, j ≠ i → ⟪z,X j⟫ = 1) ↔ z = y := by
  refine ⟨fun hz => test_family hx.span ?_,by rintro rfl; exact hy⟩
  intro j
  by_cases h : j = i
  · subst j
    have hs : ∑ k, (⟪z,X k⟫ - ⟪y,X k⟫) = 0 := by
      rw [sum_sub_distrib,← inner_sum,← inner_sum,hx.sum_eq_zero,inner_zero_right,
        inner_zero_right,sub_self]
    rw [sum_eq_single i (fun k _ hk => by rw [hz k hk,hy k hk,sub_self]) (by simp)] at hs
    exact sub_eq_zero.mp hs
  exact (hz j h).trans (hy j h).symm

/-- Multiplying either simplex by m+1 gives the polar vertices of the
other. Each is the unique normal taking value one on the opposite facet. -/
theorem simplex_polar (hd : Fintype.card ι = d+1) (h : EqualityGram X Y C D)
    (i : ι) (z : Space d) :
    let m : ℝ := Fintype.card ι
    ((∀ j, j ≠ i → ⟪z,X j⟫ = 1) ↔ z = (m+1) • Y i) ∧
    ((∀ j, j ≠ i → ⟪z,Y j⟫ = 1) ↔ z = (m+1) • X i) := by
  obtain ⟨hx,hy⟩ := simplices hd h
  have hm : 0 < (Fintype.card ι:ℝ) := by rw [hd]; positivity
  refine ⟨opposite_facet hx i _ z ?_,opposite_facet hy i _ z ?_⟩
  · intro j hj
    rw [real_inner_smul_left,real_inner_comm,h.2.2,if_neg hj,sub_zero]
    field_simp
  · intro j hj
    rw [real_inner_smul_left,h.2.2,if_neg hj.symm,sub_zero]
    field_simp

end SC.Reciprocal
