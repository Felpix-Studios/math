import SphericalCodes.Path.BalanceEntry
import SphericalCodes.Reciprocal.Coloring

/-! # The scaled convolution equation is the coloring equation -/
noncomputable section
namespace SC.Path.Balance
open SC.Constructions SC.Reciprocal Matrix
variable {m : ℕ} [NeZero m] {R L : ℝ} {e h : ZMod m → ℝ}

def scaled (R : ℝ) (f : ZMod m → ℝ) := (R^2)⁻¹ • circulant f

omit [NeZero m] in
lemma coloring (he : signs e) : Coloring (circulant e) := by
  refine ⟨circulant_isSymm_iff.mpr he.1,fun i => by simp [he.2.1],?_⟩
  exact fun _ _ hij => (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (he.2.2 _ (sub_ne_zero.mpr hij))

namespace Solution
variable (q : Solution R L e h) (p : Column R L e) (s : Size m R L)
include q p s

lemma positive (x : ZMod m → ℝ) : 0 ≤ x ⬝ᵥ (h ⋆ᵣ x) := by
  have hv := v_even p.sign.1 q.even
  have hr := s.pos
  have he : (2 * R^2) • (h ⋆ᵣ x) =
      v e h ⋆ᵣ (v e h ⋆ᵣ x) - h ⋆ᵣ (h ⋆ᵣ x) := by
    rw [← smul_cv,q.eqn,sub_cv,cv_assoc,cv_assoc]
  have hl : len (h ⋆ᵣ x) ≤ len (v e h ⋆ᵣ x) := by
    have hnorm := congrArg len he
    rw [len_smul,abs_of_pos (show 0 < 2*R^2 by positivity)] at hnorm
    have hbound := (len_sub _ _).trans
      (add_le_add (p.v_op s q.small (v e h ⋆ᵣ x)) (s.ball' q.small (h ⋆ᵣ x)))
    apply (mul_le_mul_iff_right₀ (show 0 < R^2 by positivity)).mp
    linarith only [hnorm,hbound,mul_nonneg (sq_nonneg R) (len_nn (v e h ⋆ᵣ x))]
  have he' := congrArg (fun y => x ⬝ᵥ y) he
  simp only [dotProduct_smul,smul_eq_mul,dotProduct_sub,hv.dot_cv x,q.even.dot_cv x,
    ← len_sq_dot] at he'
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2*R^2 by positivity)
  rw [dotProduct_comm x,he']
  exact sub_nonneg.mpr (pow_le_pow_left₀ (len_nn _) hl 2)

lemma root : H (scaled R (v e h)) = scaled R h := by
  have hp := s.pos
  apply H_unique
  · refine PosSemidef.one.add (PosSemidef.smul ?_ (by positivity))
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (circulant_isSymm_iff.mpr q.even)) ?_
    intro x
    rw [star_trivial]
    exact q.positive p s x
  · have he := congrArg circulant q.eqn
    rw [circulant_smul,circulant_sub] at he
    have hf : circulant (v e h) * circulant (v e h) =
        (2 * R^2) • circulant h + circulant h * circulant h := by
      rw [circulant_mul,circulant_mul]
      exact (eq_sub_iff_add_eq.mp he).symm
    simp only [scaled,Matrix.smul_mul,Matrix.mul_smul,hf,smul_add]
    rw [smul_smul _ (2*R^2),show (R^2)⁻¹ * (2*R^2) = 2 by field_simp,two_smul]
    simp only [smul_add]
    abel

lemma fixed :
    (scaled R (v e h)).IsSymm ∧
    scaled R (v e h) = step (circulant e) (scaled R (v e h)) ∧
    ∀ i, ∑ j, scaled R (v e h) i j = total e h / R^2 := by
  refine ⟨(circulant_isSymm_iff.mpr (v_even p.sign.1 q.even)).smul _,?_,?_⟩
  · ext i j
    rw [step,Matrix.of_apply,S_apply,q.root p s,ZMod.card,s.card]
    simp only [scaled,Matrix.smul_apply,smul_eq_mul,circulant_apply,v,
      Pi.smul_apply,Pi.sub_apply,Pi.mul_apply]
    ring
  · intro i
    simp only [scaled,Matrix.smul_apply,smul_eq_mul,circulant_apply,← Finset.mul_sum]
    rw [show (∑ j, v e h (i-j)) = ∑ j, v e h j from (Equiv.subLeft i).sum_comp (v e h),
      total,div_eq_inv_mul]

end Solution
end SC.Path.Balance
