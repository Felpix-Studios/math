import SphericalCodes.Capacity.ThreeCells
import SphericalCodes.Kernel.Rectangle
import SphericalCodes.Recovery.Minimum
import SphericalCodes.Residual.Lift
import SphericalCodes.Strong.Envelope

/-!
# Equal intervals and the three-cell kernel

The matrix on normalized interval indicators is the table of kernel
values divided by the number of cells. When the centers vanish, a
Gram realization of the complementary matrix supplies the Schur bound.
-/

noncomputable section
namespace SC.Capacity
open Kernel EndStatement
open scoped RealInnerProductSpace Matrix

private lemma paired_step {h m : ℕ} (hm : 0 < m) (hh : h ≤ m) {s : ℝ} (hs : 0 ≤ s)
    (B : Mat m) (hb : ∀ i j, |B i j| ≤ s) (W : Fin m → Space (m-h))
    (hw : Matrix.gram ℝ W = 1-B) : Admissible h (m*s) (lift B) 0 0 := by
  have ht : (1-B).IsHermitian := by
    rw [← hw]
    exact (Matrix.posSemidef_gram ℝ W).isHermitian
  have hr : Blocks.Realized (m-h) 0 0 (1-B) := by
    refine ⟨fun _ => 0,W,?_,by simp,hw⟩
    ext i j
    simp [Matrix.gram_apply]
  obtain ⟨P,Q,hq⟩ := Residual.lift_schur ht hh hr
  rw [lift_zero] at hq
  have hD : star (lift B) = lift B := by
    have h := hq.pos.isSelfAdjoint.star_eq
    rwa [star_sub,star_one,sub_right_inj] at h
  have h0 : Bounded 0 := ⟨0,le_rfl,by simp [Bound,Upper]⟩
  have hd := bound_lift hm hb
  refine ⟨⟨_,by positivity,hd⟩,h0,h0,hD,star_zero _,⟨P,Q,hq⟩,?_⟩
  intro σ τ hσ hτ
  have he : |σ*τ| = 1 := by rw [abs_mul,hσ,hτ,one_mul]
  rcases eq_or_eq_neg_of_abs_eq he with h | h
  · simpa only [star_zero,smul_zero,add_zero,h,one_smul,zero_sub] using hd.2
  · simpa only [star_zero,smul_zero,add_zero,h,neg_one_smul,zero_sub,neg_neg] using hd.1

/-- Section 6. The projection onto the indicators of h equal intervals
has kernel h on the diagonal squares and zero elsewhere. -/
theorem intervals_admissible {h : ℕ} (hh : 0 < h) :
    Admissible h (h:ℝ) (P h) 0 0 := by
  have hb (i j : Fin h) : |(1 : Mat h) i j| ≤ 1 := by
    rw [Matrix.one_apply]
    split <;> norm_num
  simpa only [mul_one,lift_one] using paired_step hh le_rfl zero_le_one 1 hb
    (fun _ => 0) (by ext; simp [Matrix.gram_apply])

theorem kappa_le_intervals {h : ℕ} (hh : 0 < h) : Fixed.kappa h ≤ h :=
  (intervals_admissible hh).kappa_le

private lemma threeCells_matrix :
    (Matrix.of fun i j : Fin 3 => threeCells.D i j / 3) =
      1 - Matrix.of (fun _ _ => (1:ℝ)/2) := by
  ext i j
  rw [Matrix.of_apply,(threeCells_blocks i j).2.2,Matrix.sub_apply,
    Matrix.one_apply,Matrix.of_apply]
  split <;> norm_num

/-- The normalized operator is the cell projection minus 3/2 times
the projection onto constant functions. -/
theorem threeCells_operator :
    lift (Matrix.of fun i j : Fin 3 => threeCells.D i j / 3) = P 3 - (3/2 : ℝ) • J := by
  rw [threeCells_matrix,lift_sub,lift_one,Limit.lift_const (by decide : 0 < 3)]
  norm_num

/-- Section 12. The complementary matrix is the Gram matrix of three
identical vectors in a line, leaving two dimensions of nullity. -/
theorem threeCells_admissible :
    Admissible 2 (3/2) (lift (Matrix.of fun i j : Fin 3 => threeCells.D i j / 3)) 0 0 := by
  rw [threeCells_matrix,show (3:ℝ)/2 = (↑(3:ℕ):ℝ) * (1/2) by norm_num]
  let u : Space (3-2) := EuclideanSpace.single 0 (Real.sqrt (1/2))
  refine paired_step (by decide) (by decide) (by norm_num) _ ?_ (fun _ => u) ?_
  · intro i j
    rw [Matrix.sub_apply,Matrix.one_apply,Matrix.of_apply]
    split <;> norm_num
  · ext i j
    rw [Matrix.gram_apply,sub_sub_cancel,Matrix.of_apply]
    simp [u]

theorem kappa_two_le_three_halves : Fixed.kappa 2 ≤ 3/2 :=
  threeCells_admissible.kappa_le

/-- Each nonzero eigenspace lies in the span of the cell indicators.
The embedding identifies it with the corresponding matrix eigenspace. -/
lemma lift_eigenspace {m : ℕ} (B : Mat m) {t : ℝ} (ht : t ≠ 0) :
    Module.End.eigenspace (lift B).toLinearMap t =
      (Module.End.eigenspace B.toEuclideanLin t).map (embed m).toLinearMap := by
  ext x
  rw [Submodule.mem_map,Module.End.mem_eigenspace_iff]
  constructor
  · intro hx
    change lift B x = t • x at hx
    have hy : embed m ((embed m).adjoint x) = x := by
      have h := congrArg (fun T : Op => T x) (P_lift B)
      change P m (lift B x) = lift B x at h
      rw [hx,map_smul] at h
      exact smul_right_injective H ht h
    refine ⟨_,Module.End.mem_eigenspace_iff.mpr ?_,hy⟩
    apply embed_injective m
    rw [map_smul,hy]
    exact hx
  · rintro ⟨y,hy,rfl⟩
    rw [Module.End.mem_eigenspace_iff] at hy
    change lift B (embed m y) = t • embed m y
    rw [lift_apply,adjoint_embed_embed,hy,map_smul]

/-- The multiplicities 2 and 1 refer to the operator on the entire
unit interval. There are no other nonzero eigenvalues. -/
theorem threeCells_multiplicity {t : ℝ} (ht : t ≠ 0) :
    Module.finrank ℝ (Module.End.eigenspace (P 3 - (3/2 : ℝ) • J).toLinearMap t) =
      if t = 1 then 2 else if t = -(1/2) then 1 else 0 := by
  let B := Matrix.of fun i j : Fin 3 => threeCells.D i j / 3
  have hb : B.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    apply Matrix.IsSymm.ext
    intro i j
    simp [B,(fun a b => (threeCells_blocks a b).2.2),eq_comm]
  have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hb).isFinitelySemisimple
  have hroots : B.toEuclideanLin.charpoly.roots = ({1,1,-(1/2)} : Multiset ℝ) := by
    rw [Matrix.toEuclideanLin,Matrix.toLpLin_eq_toLin,Matrix.charpoly_toLin]
    exact threeCells_spectrum
  rw [← threeCells_operator,lift_eigenspace B ht,
    ← (Submodule.equivMapOfInjective (embed 3).toLinearMap (embed_injective 3) _).finrank_eq,
    ← hsym.maxGenEigenspace_eq_eigenspace,LinearMap.finrank_maxGenEigenspace_eq,
    ← Polynomial.count_roots,hroots]
  by_cases h : t = 1
  · subst t; norm_num [Multiset.count_cons]
  by_cases hn : t = -(1/2)
  · subst t; norm_num
  rw [if_neg h,if_neg hn]
  exact Multiset.count_eq_zero.mpr (by simpa [h] using hn)

end SC.Capacity
