import SphericalCodes.Reciprocal.Root

/-! # Centered reciprocal blocks and the sum of squares in each row -/
noncomputable section
namespace SC.Reciprocal
open Matrix SC.Constructions Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : Matrix ι ι ℝ}

def plus (V : Matrix ι ι ℝ) := proj ι + H V - V
def minus (V : Matrix ι ι ℝ) := proj ι + H V + V
def S (V : Matrix ι ι ℝ) := avg ι + avg ι - H V

lemma S_apply (i j : ι) : S V i j = 2/(Fintype.card ι:ℝ) - H V i j := by
  rw [S,Matrix.sub_apply,Matrix.add_apply,avg_apply]
  ring

lemma S_symm (hv : V.IsSymm) : (S V).IsSymm :=
  (avg_symm.add avg_symm).sub (H_symm hv)

omit [DecidableEq ι] in
lemma avg_psd : (avg ι).PosSemidef := by
  have hp := posSemidef_vecMulVec_self_star (fun _ : ι => (1:ℝ))
  convert hp.smul (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))) using 1
  ext i j
  simp [vecMulVec]

lemma proj_sum (i : ι) : ∑ j, proj ι i j = 0 := by
  simp only [proj,Matrix.sub_apply,sum_sub_distrib,avg_row]
  simp [Matrix.one_apply]

lemma proj_psd : (proj ι).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (proj ι)
  rwa [conjTranspose_eq_transpose_of_trivial,proj_symm.eq,mul_proj_of_centered proj_sum] at h

lemma plus_symm (hv : V.IsSymm) : (plus V).IsSymm :=
  (proj_symm.add (H_symm hv)).sub hv

lemma minus_symm (hv : V.IsSymm) : (minus V).IsSymm :=
  (proj_symm.add (H_symm hv)).add hv

lemma plus_row (hv : V.IsSymm) (hr : ∀ i, ∑ j, V i j = 0) (i : ι) :
    ∑ j, plus V i j = 0 := by
  simp only [plus,Matrix.sub_apply,Matrix.add_apply,sum_sub_distrib,sum_add_distrib,proj_sum,
    H_center hv hr,hr,add_zero,sub_zero]

lemma minus_row (hv : V.IsSymm) (hr : ∀ i, ∑ j, V i j = 0) (i : ι) :
    ∑ j, minus V i j = 0 := by
  simp only [minus,Matrix.add_apply,sum_add_distrib,proj_sum,H_center hv hr,hr,add_zero]

omit [DecidableEq ι] in
lemma avg_mul_zero {A : Matrix ι ι ℝ} (ha : A.IsSymm) (hr : ∀ i, ∑ j, A i j = 0) :
    avg ι * A = 0 := by
  have h := congrArg Matrix.transpose (mul_avg_of_centered hr)
  rwa [transpose_mul,avg_symm.eq,ha.eq,transpose_zero] at h

lemma plus_psd (hv : V.IsSymm) (hr : ∀ i, ∑ j, V i j = 0) : (plus V).PosSemidef := by
  have h := (H_pos hv).posSemidef.conjTranspose_mul_mul_same (proj ι)
  rwa [conjTranspose_eq_transpose_of_trivial,proj_symm.eq,Matrix.mul_assoc,
    sub_mul,add_mul,one_mul,mul_proj_of_centered (H_center hv hr),mul_proj_of_centered hr,
    show proj ι + H V - V = plus V from rfl,proj_mul_of_centered (plus_symm hv) (plus_row hv hr)] at h

lemma plus_mul_minus (hv : V.IsSymm) (hr : ∀ i, ∑ j, V i j = 0) :
    plus V * minus V = proj ι := by
  have h : (1 + H V - V)*(1 + H V + V) = 1 := by
    rw [sub_mul,add_mul,one_mul,mul_add,mul_add,mul_add,mul_add,mul_one,mul_one,
      H_comm hv,← H_square hv]
    abel
  have h1 : 1 + H V - V = plus V + avg ι := by unfold plus proj; abel
  have h2 : 1 + H V + V = minus V + avg ι := by unfold minus proj; abel
  rw [h1,h2,add_mul,mul_add,mul_add,mul_avg_of_centered (plus_row hv hr),
    avg_mul_zero (minus_symm hv) (minus_row hv hr),mul_avg_of_row avg_row,
    add_zero,zero_add] at h
  exact eq_sub_of_add_eq h

lemma row_square (hv : V.IsSymm) (i : ι) :
    (∑ j, ((S V i j)^2 - V i j ^ 2)) =
      4/(Fintype.card ι:ℝ) - 2*H V i i - 4/(Fintype.card ι:ℝ)*(∑ j, H V i j) := by
  have h1 : (∑ j, H V i j ^ 2) + H V i i + H V i i = ∑ j, V i j ^ 2 := by
    rw [← Spectral.sq_diag (H_psd hv).isHermitian,
      ← Spectral.sq_diag (isHermitian_iff_isSymm.mpr hv)]
    exact congrArg (fun A : Matrix ι ι ℝ => A i i) (H_square hv)
  have hm : (Fintype.card ι:ℝ) ≠ 0 := by
    have : Nonempty ι := ⟨i⟩
    exact_mod_cast Fintype.card_pos.ne'
  have h2 (j : ι) : S V i j ^ 2 = (2/(Fintype.card ι:ℝ))^2 -
      4/(Fintype.card ι:ℝ)*H V i j + H V i j ^ 2 := by rw [S_apply]; ring
  have h3 : (Fintype.card ι:ℝ) * (2/(Fintype.card ι:ℝ))^2 = 4/(Fintype.card ι:ℝ) := by
    field_simp
    norm_num
  simp only [h2,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,← mul_sum,h3]
  linarith only [h1]

structure Admissible (V : Matrix ι ι ℝ) (a : ℝ) : Prop where
  symm : V.IsSymm
  diag : ∀ i, V i i = 0
  row : ∀ i, ∑ j, V i j = 0
  hdiag : ∀ i, H V i i = a
  cap : ∀ i j, i ≠ j → H V i j + |V i j| ≤ 2/(Fintype.card ι:ℝ)

namespace Admissible
variable {a : ℝ} (p : Admissible V a)

include p

lemma nonneg [Nonempty ι] : 0 ≤ a := by
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  rw [← p.hdiag i]
  exact (H_psd p.symm).diag_nonneg

lemma bound [Nonempty ι] : a ≤ 2/(Fintype.card ι:ℝ) := by
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  have h : 0 ≤ ∑ j, ((S V i j)^2 - V i j ^ 2) := by
    apply sum_nonneg
    intro j _
    by_cases hij : i = j
    · subst j; rw [p.diag]; nlinarith
    · apply sub_nonneg.mpr
      rw [← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      rw [S_apply]; linarith [p.cap i j hij]
  rw [row_square p.symm,H_center p.symm p.row,p.hdiag] at h
  simp only [div_eq_mul_inv] at h ⊢
  linarith

lemma cap_all (i j : ι) : |V i j| ≤ S V i j := by
  have : Nonempty ι := ⟨i⟩
  rw [S_apply]
  by_cases hij : i = j
  · subst j; rw [p.diag,p.hdiag,abs_zero]; linarith [p.bound]
  · linarith [p.cap i j hij]

end Admissible
end SC.Reciprocal
