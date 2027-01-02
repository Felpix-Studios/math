import SphericalCodes.Reciprocal.CrossError

/-! # Centering a small perturbation of a reciprocal pair -/
noncomputable section
namespace SC.Reciprocal
open Matrix SC.Rigidity SC.Constructions Finset
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

def centered (A : Matrix ι ι ℝ) := proj ι * A * proj ι

lemma centered_symm {A : Matrix ι ι ℝ} (h : A.IsSymm) : (centered A).IsSymm := by
  rw [IsSymm,centered,transpose_mul,transpose_mul,proj_symm.eq,h.eq,Matrix.mul_assoc]

lemma centered_row (A : Matrix ι ι ℝ) (i : ι) : ∑ j, centered A i j = 0 := by
  simp only [centered,Matrix.mul_apply]
  rw [sum_comm]
  simp only [← mul_sum,proj_sum,mul_zero,sum_const_zero]

lemma proj_entry {A : Matrix ι ι ℝ} {t : ℝ} (h : ∀ i j, |A i j| ≤ t) (i j : ι) :
    |(A * proj ι) i j| ≤ 2 * t := by
  rw [proj,mul_sub,mul_one,Matrix.sub_apply]
  refine (abs_sub _ _).trans ?_
  rw [two_mul]
  refine add_le_add (h i j) ?_
  rw [Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k, t * avg ι j k := by
      refine sum_le_sum fun k _ => ?_
      rw [abs_mul,avg_apply,avg_apply,abs_of_nonneg (by positivity : 0 ≤ (Fintype.card ι:ℝ)⁻¹)]
      exact mul_le_mul_of_nonneg_right (h i k) (by positivity)
    _ = _ := by rw [← mul_sum,avg_row,mul_one]

lemma centered_entry {A : Matrix ι ι ℝ} {t : ℝ} (h : ∀ i j, |A i j| ≤ t) (i j : ι) :
    |centered A i j| ≤ 4 * t := by
  have h1 := proj_entry (A := (A * proj ι)ᵀ) (t := 2*t) (fun i j => proj_entry h j i) j i
  change |((A * proj ι)ᵀ * proj ι)ᵀ i j| ≤ _ at h1
  rw [transpose_mul,proj_symm.eq,transpose_transpose,← Matrix.mul_assoc] at h1
  rw [centered]
  linarith only [h1]

lemma avg_norm_comm {A : Matrix ι ι ℝ} (h : A.IsSymm) : ‖avg ι * A‖ = ‖A * avg ι‖ := by
  rw [← frobenius_norm_transpose,transpose_mul,h.eq,avg_symm.eq]

lemma centered_norm [Nonempty ι] {A : Matrix ι ι ℝ} (h : A.IsSymm) :
    ‖A - centered A‖ ≤ 3 * ‖A * avg ι‖ := by
  rw [centered,proj,show A - (1 - avg ι) * A * (1 - avg ι) =
    A * avg ι + (avg ι * A - avg ι * (A * avg ι)) by noncomm_ring]
  have h1 := norm_mul_le (avg ι) (A * avg ι)
  rw [norm_avg,one_mul] at h1
  refine (norm_add_le _ _).trans ?_
  linarith only [h1,norm_sub_le (avg ι * A) (avg ι * (A * avg ι)),avg_norm_comm h]

def shifted (X : Idx d → V d) := (w d)⁻¹ • gram ℝ X + avg (Idx d)

def raw (p : Pair d) := (1/2:ℝ) • (shifted p.Y - shifted p.X)
def midpoint (p : Pair d) := (1/2:ℝ) • (shifted p.X + shifted p.Y)

lemma shifted_symm (X : Idx d → V d) : (shifted X).IsSymm :=
  ((gram_symm X).smul _).add avg_symm

lemma raw_symm (p : Pair d) : (raw p).IsSymm :=
  ((shifted_symm p.Y).sub (shifted_symm p.X)).smul _

lemma midpoint_psd (p : Pair d) : (midpoint p).PosSemidef := by
  have hw : 0 ≤ (w d)⁻¹ := inv_nonneg.mpr (by linarith [p.w_low])
  have hp (X : Idx d → V d) : (shifted X).PosSemidef :=
    ((posSemidef_gram ℝ X).smul hw).add avg_psd
  exact ((hp p.X).add (hp p.Y)).smul (by norm_num : (0:ℝ) ≤ 1/2)

lemma raw_eq (p : Pair d) :
    raw p = (1/2:ℝ) • ((w d)⁻¹ • (gram ℝ p.Y - gram ℝ p.X)) := by
  rw [raw,shifted,shifted,add_sub_add_right_eq_sub,smul_sub (w d)⁻¹]

lemma raw_entry (p : Pair d) (i j : Idx d) : |raw p i j| ≤ 1100 * p.r := by
  have hw : 0 < w d := by linarith [p.w_low]
  have h : |⟪p.Y i,p.Y j⟫ - ⟪p.X i,p.X j⟫| ≤ 1030 * p.r := by
    by_cases hij : i = j
    · subst j; rw [p.hX,p.hY,sub_self,abs_zero]; linarith [p.r_pos]
    have hu := (abs_le.mp (p.UU_abs i j)).1
    simp only [Pair.U,real_inner_smul_left,real_inner_smul_right,
      inner_add_left,inner_add_right] at hu
    have hs := p.σ_le
    unfold Pair.σ at hs
    rw [abs_le]
    constructor <;> linarith only [hu,p.hXX i j hij,p.hYY i j hij,p.hXY i j hij,
      p.hXY j i (Ne.symm hij),real_inner_comm (p.X j) (p.Y i),hs,p.r_pos]
  rw [raw_eq,Matrix.smul_apply,Matrix.smul_apply,Matrix.sub_apply,gram_apply,gram_apply,
    smul_eq_mul,smul_eq_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2),
    abs_of_pos (inv_pos.mpr hw),inv_mul_eq_div,← mul_div_assoc,div_le_iff₀ hw]
  linarith only [h,mul_le_mul_of_nonneg_right p.w_low p.r_pos.le,p.r_pos]

end SC.Reciprocal
