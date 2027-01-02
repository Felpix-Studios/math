import SphericalCodes.Reciprocal.Coloring

/-! # Vertex-transitive self-complementary graphs -/
noncomputable section
namespace SC.Reciprocal
open Matrix SC.Constructions EndStatement
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V E : Matrix ι ι ℝ}

lemma root_permutation (hv : V.IsSymm) (f : Equiv.Perm ι) :
    H (V.submatrix f f) = (H V).submatrix f f := by
  apply H_unique
  · exact PosSemidef.one.add ((H_psd hv).submatrix f)
  · rw [submatrix_mul_equiv,submatrix_mul_equiv,← H_square hv,
      submatrix_add,submatrix_add]
    rfl

lemma root_neg (V : Matrix ι ι ℝ) : H (-V) = H V := by
  rw [H,H,sq,sq,neg_mul_neg]

namespace Coloring

lemma permute_fixed (hv : V.IsSymm) (h : V = step E V) (f : Equiv.Perm ι) :
    V.submatrix f f = step (E.submatrix f f) (V.submatrix f f) := by
  ext i j
  change V (f i) (f j) = E (f i) (f j) * S (V.submatrix f f) i j
  rw [S_apply,root_permutation hv]
  have ha := congrArg (fun A : Matrix ι ι ℝ => A (f i) (f j)) h
  simpa only [step,Matrix.of_apply,S_apply,submatrix_apply] using ha

/-- Every vertex-transitive graph admitting a color swap supplies a pair. -/
theorem transitive (p : Coloring E) (hm : 2 ≤ Fintype.card ι)
    (htrans : ∀ i j, ∃ f : Equiv.Perm ι, f i = j ∧ E.submatrix f f = E)
    (hswap : ∃ f : Equiv.Perm ι, E.submatrix f f = -E) :
    ∃ C D, StochasticPair C D ∧ Supports E C D := by
  obtain ⟨V,⟨hv,h,hiff,_⟩,_⟩ := p.test hm
  have hc (i j : ι) : ∑ k, V i k = ∑ k, V j k := by
    obtain ⟨f,rfl,hf⟩ := htrans i j
    have h' := permute_fixed hv h f
    rw [hf] at h'
    have he := p.unique (hv.submatrix f) hv h' h
    rw [← Equiv.sum_comp f (V (f i))]
    exact Finset.sum_congr rfl fun k _ => (congrArg (fun A : Matrix ι ι ℝ => A i k) he).symm
  obtain ⟨f,hf⟩ := hswap
  have h' := permute_fixed hv h f
  rw [hf] at h'
  have hneg : -(V.submatrix f f) = step E (-(V.submatrix f f)) := by
    ext i j
    rw [step,Matrix.of_apply,S_apply,root_neg]
    have ha := congrArg (fun A : Matrix ι ι ℝ => A i j) h'
    simpa only [Matrix.neg_apply,step,Matrix.of_apply,S_apply,neg_mul,neg_neg] using
      congrArg Neg.neg ha
  have he := p.unique (hv.submatrix f).neg hv hneg h
  apply hiff.mp
  intro i
  have ht : -(∑ k, V (f i) k) = ∑ k, V i k := by
    rw [← Equiv.sum_comp f (V (f i)),← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => congrArg (fun A : Matrix ι ι ℝ => A i k) he
  linarith only [ht,hc i (f i)]

end Coloring
end SC.Reciprocal
