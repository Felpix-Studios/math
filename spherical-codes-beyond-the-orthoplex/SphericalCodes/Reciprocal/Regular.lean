import SphericalCodes.Constructions.Paley

/-! # Strongly regular graphs and the two constant weights -/
noncomputable section
namespace SC.Reciprocal
open Matrix SC.Constructions EndStatement Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {B : Matrix ι ι ℝ} {l : ℝ}

structure Regular (B : Matrix ι ι ℝ) (l : ℝ) : Prop where
  sym : B.IsSymm
  diag : ∀ i, B i i = 0
  entries : ∀ i j, B i j = 0 ∨ B i j = 1
  row : ∀ i, ∑ j, B i j = l
  pos : 0 < l
  other : 0 < (Fintype.card ι:ℝ) - 1 - l

def Common (B : Matrix ι ι ℝ) (l : ℝ) : Prop :=
  ∀ i j, i ≠ j → (B*B) i j =
    if B i j = 1 then (3*l-(Fintype.card ι:ℝ)-1)/2 else l/2

def color (B : Matrix ι ι ℝ) (l : ℝ) := l⁻¹ • B
def complement (B : Matrix ι ι ℝ) (l : ℝ) :=
  ((Fintype.card ι:ℝ)-1-l)⁻¹ • (ones ι - 1 - B)

def AdjacencyIdentity (B : Matrix ι ι ℝ) (l : ℝ) : Prop :=
  (2:ℝ) • (B*B) + ((Fintype.card ι:ℝ)+1-2*l) • B =
    l • (1:Matrix ι ι ℝ) + l • ones ι

namespace Regular
variable (p : Regular B l)
include p

omit [DecidableEq ι] in
lemma diagonal (i : ι) : (B*B) i i = l := by
  rw [Matrix.mul_apply,← p.row i]
  refine sum_congr rfl fun k _ => ?_
  rw [p.sym.apply i k]
  rcases p.entries i k with h|h <;> simp [h]

lemma polynomial_iff : AdjacencyIdentity B l ↔ Common B l := by
  constructor
  · intro h i j hij
    have he := congrArg (fun M : Matrix ι ι ℝ => M i j) h
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,if_neg hij,
      ones_apply] at he
    rcases p.entries i j with hb|hb <;> norm_num [hb] at he ⊢ <;> linarith only [he]
  · intro h
    ext i j
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,ones_apply]
    by_cases hij : i = j
    · subst j; rw [p.diagonal,p.diag,if_pos rfl]; ring
    rw [h i j hij,if_neg hij]
    rcases p.entries i j with hb|hb <;> norm_num [hb] <;> ring

lemma product_iff :
    color B l * complement B l + color B l * complement B l = color B l + complement B l ↔
    AdjacencyIdentity B l := by
  let r := (Fintype.card ι:ℝ)-1-l
  have h1 : B * ones ι = l • ones ι := by
    ext i j; simp [Matrix.mul_apply,p.row]
  have h2 : color B l * complement B l =
      l⁻¹ • (r⁻¹ • (l • ones ι - B - B*B)) := by
    rw [color,complement,Matrix.smul_mul,Matrix.mul_smul,mul_sub,mul_sub,h1,mul_one]
  have hl := p.pos
  have hr : 0 < r := p.other
  rw [h2,AdjacencyIdentity]
  constructor <;> intro h <;> ext i j <;>
    have he := congrArg (fun M : Matrix ι ι ℝ => M i j) h
  all_goals
    simp only [color,complement,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      smul_eq_mul,ones_apply,← show r = (Fintype.card ι:ℝ) - 1 - l from rfl] at he ⊢
    field_simp at he ⊢
    unfold r at *
    linarith only [he]

lemma positive (h : AdjacencyIdentity B l) (v : ι → ℝ) (hv : (∑ i, v i) = 0) (hne : v ≠ 0) :
    0 < v ⬝ᵥ ((1 - (2:ℝ) • color B l) *ᵥ v) := by
  have hp : 0 < v ⬝ᵥ v := by simpa only [star_trivial] using dotProduct_star_self_pos_iff.mpr hne
  have hq : 0 ≤ (B *ᵥ v - (l/2) • v) ⬝ᵥ (B *ᵥ v - (l/2) • v) := by
    simp only [dotProduct]
    exact sum_nonneg fun _ _ => mul_self_nonneg _
  have he : (B *ᵥ v) ⬝ᵥ (B *ᵥ v) = v ⬝ᵥ ((B*B) *ᵥ v) := by
    nth_rw 1 [← vecMul_transpose B v]
    rw [p.sym.eq,← dotProduct_mulVec,mulVec_mulVec]
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,he,dotProduct_smul,smul_dotProduct,
    smul_dotProduct,dotProduct_smul,dotProduct_comm (B *ᵥ v) v] at hq
  have ht := congrArg (fun M : Matrix ι ι ℝ => v ⬝ᵥ (M *ᵥ v)) h
  simp only [add_mulVec,smul_mulVec,one_mulVec,ones_mulVec_zero hv,smul_zero,add_zero,
    dotProduct_add,dotProduct_smul,smul_eq_mul] at ht hq
  have hl : 0 < (Fintype.card ι:ℝ)+1 := by positivity
  have hf : 2 * (v ⬝ᵥ (B *ᵥ v)) < l * (v ⬝ᵥ v) := by
    apply lt_of_mul_lt_mul_left _ hl.le
    linarith only [hq,ht,mul_pos (mul_pos p.pos p.other) hp]
  rw [color,sub_mulVec,one_mulVec,smul_mulVec,smul_mulVec,dotProduct_sub,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  have := p.pos
  field_simp
  linarith only [hf]

/-- With a constant weight on each color, the stochastic-pair conditions
are equivalent to the two common-neighbor counts. -/
theorem pair_iff : StochasticPair (color B l) (complement B l) ↔ Common B l := by
  rw [← p.polynomial_iff]
  refine ⟨fun h => p.product_iff.mp h.hCD,fun h => ?_⟩
  have hs := p.sym.smul l⁻¹
  have ht := ((ones_symm.sub isSymm_one).sub p.sym).smul ((Fintype.card ι:ℝ)-1-l)⁻¹
  have hp := p.product_iff.mpr h
  have hl := p.pos
  have hr := p.other
  refine ⟨hs,ht,?_,?_,?_,?_,?_,?_,hp,?_,p.positive h⟩
  · intro i j
    rw [color,Matrix.smul_apply,smul_eq_mul]
    rcases p.entries i j with he|he <;> rw [he] <;> positivity
  · intro i j
    rw [complement,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Matrix.sub_apply,
      ones_apply,Matrix.one_apply]
    apply mul_nonneg (by positivity)
    by_cases hij : i = j
    · subst j; simp [p.diag]
    rw [if_neg hij]
    rcases p.entries i j with he|he <;> norm_num [he]
  · intro i; simp [color,p.diag]
  · intro i; simp [complement,p.diag]
  · intro i; simp [color,← mul_sum,p.row,hl.ne']
  · intro i; simp [complement,Matrix.one_apply,sum_sub_distrib,← mul_sum,p.row,hr.ne']
  · have he := congrArg transpose hp
    rwa [transpose_add,transpose_add,transpose_mul,
      show (color B l)ᵀ = color B l from hs,show (complement B l)ᵀ = complement B l from ht] at he

end Regular
end SC.Reciprocal
