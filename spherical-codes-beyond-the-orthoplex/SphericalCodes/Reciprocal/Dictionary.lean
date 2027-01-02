import SphericalCodes.Reciprocal.Blocks

/-! # Passing between the single matrix and a stochastic pair -/
noncomputable section
namespace SC.Reciprocal
open Matrix SC.Constructions EndStatement Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V C D : Matrix ι ι ℝ}

def left (V : Matrix ι ι ℝ) := (1/2:ℝ) • (S V + V)
def right (V : Matrix ι ι ℝ) := (1/2:ℝ) • (S V - V)

lemma side_left : side (left V) = plus V := by
  rw [side,left,smul_smul,show (2:ℝ) * (1/2) = 1 by norm_num,one_smul,S,plus,proj]
  abel

lemma side_right : side (right V) = minus V := by
  rw [side,right,smul_smul,show (2:ℝ) * (1/2) = 1 by norm_num,one_smul,S,minus,proj]
  abel

lemma recover_product (hc : ∀ i, ∑ j, C i j = 1) (hd : ∀ i, ∑ j, D i j = 1)
    (hs : D.IsSymm) (he : side C * side D = proj ι) :
    C*D + C*D = C+D := by
  unfold side proj at he
  simp only [two_smul] at he
  rw [add_mul,mul_add,mul_add,mul_avg_of_row avg_row,sub_mul _ _ (avg ι),one_mul,
    add_mul,mul_avg_of_row hc,mul_sub (avg ι),mul_one,mul_add,avg_mul_of_row hs hd] at he
  have h : (1 - (C+C))*(1 - (D+D)) = 1 := by
    apply add_right_cancel (b := -(avg ι))
    rw [← sub_eq_add_neg,← sub_eq_add_neg,← he]
    abel
  rw [sub_mul,one_mul,mul_sub,mul_one,add_mul,mul_add] at h
  ext i j
  have e := congrArg (fun A : Matrix ι ι ℝ => A i j) h
  simp only [Matrix.add_apply,Matrix.sub_apply] at e ⊢
  linarith only [e]

lemma to_pair (p : Admissible V (2/(Fintype.card ι:ℝ))) :
    StochasticPair (left V) (right V) := by
  have hs := S_symm p.symm
  have hl := (hs.add p.symm).smul (1/2:ℝ)
  have hr := (hs.sub p.symm).smul (1/2:ℝ)
  have hlr (i : ι) : ∑ j, left V i j = 1 := by
    simp only [left,S,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.sub_apply,
      ← mul_sum,sum_add_distrib,sum_sub_distrib,p.row,H_center p.symm p.row,avg_row]
    norm_num
  have hrr (i : ι) : ∑ j, right V i j = 1 := by
    simp only [right,S,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.sub_apply,
      ← mul_sum,sum_add_distrib,sum_sub_distrib,p.row,H_center p.symm p.row,avg_row]
    norm_num
  have he := plus_mul_minus p.symm p.row
  rw [← side_left,← side_right] at he
  have hp := recover_product hlr hrr hr he
  refine ⟨hl,hr,?_,?_,?_,?_,hlr,hrr,hp,?_,?_⟩
  · intro i j
    simp only [left,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply]
    linarith only [p.cap_all i j,neg_abs_le (V i j)]
  · intro i j
    simp only [right,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply]
    linarith only [p.cap_all i j,le_abs_self (V i j)]
  · intro i
    simp [left,S_apply,p.diag,p.hdiag]
  · intro i
    simp [right,S_apply,p.diag,p.hdiag]
  · have h := congrArg Matrix.transpose hp
    rwa [transpose_add,transpose_mul,show (left V)ᵀ = left V from hl,
      show (right V)ᵀ = right V from hr,transpose_add,
      show (left V)ᵀ = left V from hl,show (right V)ᵀ = right V from hr] at h
  · intro v hv hv'
    have h0 : avg ι *ᵥ v = 0 := by ext i; simp [mulVec,dotProduct,← mul_sum,hv]
    have h1 : 1 - (2:ℝ) • left V = 1 + H V - V - (avg ι + avg ι) := by
      rw [left,smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul,S]
      abel
    have hpos := (H_pos p.symm).dotProduct_mulVec_pos hv'
    rw [h1,Matrix.sub_mulVec,Matrix.add_mulVec,h0,zero_add,sub_zero]
    simpa only [star_trivial] using hpos

lemma dictionary (p : StochasticPair C D) :
    H (C-D) = avg ι + avg ι - (C+D) := by
  apply H_unique
  · have h : 1 + (avg ι + avg ι - (C+D)) =
        (1/2:ℝ) • (side C + side D) + avg ι := by
      ext i j
      simp only [side,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul]
      ring
    rw [h]
    exact (((side_psd_left p).add (side_psd_right p)).smul (by norm_num : (0:ℝ) ≤ 1/2)).add avg_psd
  · have hca := mul_avg_of_row p.hCrow
    have hda := mul_avg_of_row p.hDrow
    have hac := avg_mul_of_row p.hCsym p.hCrow
    have had := avg_mul_of_row p.hDsym p.hDrow
    have haa := mul_avg_of_row (avg_row (ι := ι))
    simp only [sub_mul,mul_sub,add_mul,mul_add,hca,hda,hac,had,haa]
    have h1 := p.hCD
    have h2 := p.hDC
    ext i j
    have he := congrArg (fun A : Matrix ι ι ℝ => A i j) h1
    have he' := congrArg (fun A : Matrix ι ι ℝ => A i j) h2
    simp only [Matrix.add_apply,Matrix.sub_apply] at he he' ⊢
    linarith only [he,he']

lemma dictionary_S (p : StochasticPair C D) : S (C-D) = C+D := by
  rw [S,dictionary p]; abel

lemma from_pair (p : StochasticPair C D) :
    Admissible (C-D) (2/(Fintype.card ι:ℝ)) ∧ left (C-D) = C ∧ right (C-D) = D := by
  refine ⟨⟨p.hCsym.sub p.hDsym,?_,?_,?_,?_⟩,?_,?_⟩
  · intro i; rw [Matrix.sub_apply,p.hCdiag,p.hDdiag,sub_zero]
  · intro i; simp only [Matrix.sub_apply,sum_sub_distrib,p.hCrow,p.hDrow,sub_self]
  · intro i
    simp only [dictionary p,Matrix.sub_apply,Matrix.add_apply,avg_apply,p.hCdiag,p.hDdiag]
    ring
  · intro i j _
    have h1 : |(C-D) i j| ≤ S (C-D) i j := by
      rw [dictionary_S p,Matrix.sub_apply,Matrix.add_apply,abs_le]
      constructor <;> linarith [p.hCnonneg i j,p.hDnonneg i j]
    rw [S_apply] at h1
    linarith
  · rw [left,dictionary_S p]
    ext i j
    simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul]
    ring
  · rw [right,dictionary_S p]
    ext i j
    simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul]
    ring

lemma dictionary_abs (p : StochasticPair C D) (i j : ι) :
    S (C-D) i j = |(C-D) i j| := by
  rw [dictionary_S p,Matrix.add_apply,Matrix.sub_apply]
  rcases mul_eq_zero.mp (pair_disjoint p i j) with h | h
  · rw [h,zero_add,zero_sub,abs_neg,abs_of_nonneg (p.hDnonneg i j)]
  · rw [h,add_zero,sub_zero,abs_of_nonneg (p.hCnonneg i j)]

end SC.Reciprocal
