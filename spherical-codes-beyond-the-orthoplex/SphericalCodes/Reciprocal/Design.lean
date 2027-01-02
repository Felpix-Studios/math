import SphericalCodes.Constructions.Paley

/-! # Nonuniform weights from a symmetric incidence design -/
noncomputable section
namespace SC.Reciprocal
open Matrix SC.Constructions EndStatement Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {B : Matrix ι ι ℝ} {l : ℝ}

structure Design (B : Matrix ι ι ℝ) (l : ℝ) : Prop where
  sym : B.IsSymm
  entries : ∀ i j, B i j = 0 ∨ B i j = 1
  size : 3 * (Fintype.card ι:ℝ) = 4*l-1
  large : 4 ≤ l
  row : ∀ i, ∑ j, B i j = l
  square : B*B = (l/4) • (1:Matrix ι ι ℝ) + (3*l/4) • ones ι

def red (B : Matrix ι ι ℝ) (l : ℝ) :=
  l⁻¹ • fromBlocks (0 : Matrix ι ι ℝ) B Bᵀ 0

def blue (B : Matrix ι ι ℝ) (l : ℝ) :=
  let diagonal := (1/2:ℝ) • (ones ι - 1)
  (l-1)⁻¹ • fromBlocks diagonal (ones ι - B) (ones ι - Bᵀ) diagonal

namespace Design
variable (p : Design B l)
include p

lemma col (j : ι) : ∑ i, B i j = l := by
  simp_rw [p.sym.apply j]
  exact p.row _

lemma sum_image (x : ι → ℝ) : ∑ i, (B *ᵥ x) i = l * ∑ i, x i := by
  simp only [mulVec,dotProduct]
  rw [sum_comm]
  simp only [← sum_mul,p.col,mul_sum]

lemma image_norm (y : ι → ℝ) :
    (B *ᵥ y) ⬝ᵥ (B *ᵥ y) = l/4 * (y ⬝ᵥ y) + 3*l/4 * (∑ i, y i)^2 := by
  have hj : y ⬝ᵥ (ones ι *ᵥ y) = (∑ i, y i)^2 := by
    simp only [mulVec,dotProduct,ones_apply,one_mul,← sum_mul,sq]
  nth_rw 1 [← vecMul_transpose B y]
  rw [p.sym.eq,← dotProduct_mulVec,mulVec_mulVec,p.square,add_mulVec,smul_mulVec,
    smul_mulVec,one_mulVec,dotProduct_add,dotProduct_smul,dotProduct_smul,hj,
    smul_eq_mul,smul_eq_mul]

lemma cross_bound (x y : ι → ℝ) (h : (∑ i, x i) + (∑ i, y i) = 0) :
    2 * (x ⬝ᵥ (B *ᵥ y)) ≤ x ⬝ᵥ x + (l/4) * (y ⬝ᵥ y) := by
  have hc : (∑ i, (B *ᵥ y - x) i)^2 ≤
      (Fintype.card ι:ℝ) * ((B *ᵥ y - x) ⬝ᵥ (B *ᵥ y - x)) := by
    simpa only [card_univ,dotProduct,sq] using
      sq_sum_le_card_mul_sum_sq (s := univ) (f := B *ᵥ y - x)
  have he : ∑ i, (B *ᵥ y - x) i = (l+1) * ∑ i, y i := by
    simp only [Pi.sub_apply,sum_sub_distrib,p.sum_image]
    linarith only [h]
  rw [he,mul_pow,sub_dotProduct,dotProduct_sub,dotProduct_sub,p.image_norm,
    dotProduct_comm (B *ᵥ y) x] at hc
  have hn : 0 < (Fintype.card ι:ℝ) := by linarith only [p.size,p.large]
  have hl : (Fintype.card ι:ℝ)*(3*l/4) ≤ (l+1)^2 := by
    linarith only [congrArg (fun a => a*l) p.size,p.large]
  apply le_of_mul_le_mul_left _ hn
  linarith only [hc,mul_le_mul_of_nonneg_right hl (sq_nonneg (∑ i, y i))]

lemma positive (v : ι ⊕ ι → ℝ) (hv : ∑ i, v i = 0) (hne : v ≠ 0) :
    0 < v ⬝ᵥ ((1 - (2:ℝ) • red B l) *ᵥ v) := by
  let x := v ∘ Sum.inl
  let y := v ∘ Sum.inr
  have hi : (∑ i, x i) + (∑ i, y i) = 0 := by rw [Fintype.sum_sum_type] at hv; exact hv
  have he : v ⬝ᵥ v = x ⬝ᵥ x + y ⬝ᵥ y := Fintype.sum_sum_type (fun i => v i * v i)
  have hp : 0 < v ⬝ᵥ v := by simpa only [star_trivial] using dotProduct_star_self_pos_iff.mpr hne
  have hx : 0 ≤ x ⬝ᵥ x := sum_nonneg fun _ _ => mul_self_nonneg _
  have hy : 0 ≤ y ⬝ᵥ y := sum_nonneg fun _ _ => mul_self_nonneg _
  have hc := p.cross_bound x y hi
  have hl : 0 < l := by linarith [p.large]
  have hu : 4 * (x ⬝ᵥ (B *ᵥ y)) < l * (v ⬝ᵥ v) := by
    rw [he] at hp ⊢
    linarith only [hc,hp,mul_le_mul_of_nonneg_right p.large hx,mul_le_mul_of_nonneg_right p.large hy]
  have hxy : v ⬝ᵥ (fromBlocks (0:Matrix ι ι ℝ) B Bᵀ 0 *ᵥ v) = 2 * (x ⬝ᵥ (B *ᵥ y)) := by
    rw [fromBlocks_mulVec,zero_mulVec,zero_mulVec,zero_add,add_zero]
    unfold dotProduct
    rw [Fintype.sum_sum_type]
    change x ⬝ᵥ (B *ᵥ y) + y ⬝ᵥ (Bᵀ *ᵥ x) = _
    rw [dotProduct_comm y,mulVec_transpose,← dotProduct_mulVec,two_mul]
    rfl
  rw [red,sub_mulVec,one_mulVec,smul_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,
    dotProduct_smul,smul_eq_mul,smul_eq_mul,hxy]
  field_simp
  linarith only [hu]

lemma product : red B l * blue B l + red B l * blue B l = red B l + blue B l := by
  let X := fromBlocks (0:Matrix ι ι ℝ) B B 0
  let Y := fromBlocks ((1/2:ℝ) • (ones ι - 1)) (ones ι-B) (ones ι-B) ((1/2:ℝ) • (ones ι - 1))
  have hj : B * ones ι = l • ones ι := by ext i j; simp [Matrix.mul_apply,p.row]
  have he : X*Y + X*Y = (l-1) • X + l • Y := by
    simp only [X,Y,fromBlocks_multiply,zero_mul,zero_add,add_zero,Matrix.mul_smul,mul_sub,
      hj,p.square,mul_one,fromBlocks_add,fromBlocks_smul,fromBlocks_inj]
    refine ⟨?_,?_,?_,?_⟩ <;> module
  have hl : 0 < l := by linarith [p.large]
  have hr : 0 < l-1 := by linarith [p.large]
  simp only [red,blue,p.sym.eq]
  change l⁻¹ • X * ((l-1)⁻¹ • Y) + l⁻¹ • X * ((l-1)⁻¹ • Y) = _
  rw [Matrix.smul_mul,Matrix.mul_smul,← smul_add,← smul_add,he,smul_add,smul_add,
    smul_smul _ (l-1),inv_mul_cancel₀ hr.ne',one_smul,smul_comm _ l,smul_smul _ l,
    inv_mul_cancel₀ hl.ne',one_smul]

lemma red_row (i : ι ⊕ ι) : ∑ j, red B l i j = 1 := by
  have hl : 0 < l := by linarith [p.large]
  cases i <;> simp [red,Fintype.sum_sum_type,← mul_sum,p.sym.eq,p.row,hl.ne']

lemma blue_row (i : ι ⊕ ι) : ∑ j, blue B l i j = 1 := by
  have hr : 0 < l-1 := by linarith [p.large]
  have h : (1/2:ℝ) * ((Fintype.card ι:ℝ)-1) + ((Fintype.card ι:ℝ)-l) = l-1 := by
    linarith only [p.size]
  cases i <;>
    simp only [blue,Fintype.sum_sum_type,p.sym.eq,fromBlocks_apply₁₁,fromBlocks_apply₂₂,
      fromBlocks_apply₁₂,fromBlocks_apply₂₁,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,
      ones_apply,Matrix.one_apply,← mul_sum,sum_sub_distrib,sum_const,card_univ,
      sum_ite_eq,mem_univ,if_true,p.row,nsmul_eq_mul,mul_one]
  · rw [h,inv_mul_cancel₀ hr.ne']
  · rw [add_comm,h,inv_mul_cancel₀ hr.ne']

theorem pair : StochasticPair (red B l) (blue B l) := by
  have hl : 0 < l := by linarith [p.large]
  have hr : 0 < l-1 := by linarith [p.large]
  have hs : (red B l).IsSymm := by
    rw [IsSymm,red,transpose_smul,fromBlocks_transpose,transpose_zero,transpose_transpose]
  have ht : (blue B l).IsSymm := by
    simp only [IsSymm,blue,transpose_smul,fromBlocks_transpose,transpose_sub,ones_symm.eq,
      transpose_one,transpose_transpose]
  refine ⟨hs,ht,?_,?_,?_,?_,p.red_row,p.blue_row,p.product,?_,p.positive⟩
  · rintro (i|i) (j|j) <;>
      simp only [red,p.sym.eq,Matrix.smul_apply,smul_eq_mul,fromBlocks_apply₁₁,fromBlocks_apply₂₂,
        fromBlocks_apply₁₂,fromBlocks_apply₂₁,Matrix.zero_apply] <;>
      apply mul_nonneg (by positivity)
    · exact le_rfl
    · rcases p.entries i j with h|h <;> norm_num [h]
    · rcases p.entries i j with h|h <;> norm_num [h]
    · exact le_rfl
  · rintro (i|i) (j|j) <;>
      simp only [blue,p.sym.eq,Matrix.smul_apply,smul_eq_mul,fromBlocks_apply₁₁,fromBlocks_apply₂₂,
        fromBlocks_apply₁₂,fromBlocks_apply₂₁,Matrix.sub_apply,ones_apply,Matrix.one_apply] <;>
      apply mul_nonneg (by positivity)
    · split <;> norm_num
    · rcases p.entries i j with h|h <;> norm_num [h]
    · rcases p.entries i j with h|h <;> norm_num [h]
    · split <;> norm_num
  · rintro (i|i) <;> simp [red]
  · rintro (i|i) <;> simp [blue]
  · have he := congrArg transpose p.product
    rwa [transpose_add,transpose_add,transpose_mul,hs.eq,ht.eq] at he

end Design
end SC.Reciprocal
