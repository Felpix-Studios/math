import SphericalCodes.Reciprocal.Dictionary

/-! # Reciprocal construction and sharpness of the stability coefficient -/
noncomputable section
namespace SC.Reciprocal
open Matrix SC.Constructions EndStatement Finset
open scoped RealInnerProductSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
variable {V : Matrix ι ι ℝ} {a : ℝ}

def ξ (m a : ℝ) := m / (m - 1 + m*a)
def ceiling (m a : ℝ) := 1 / (m - 1 + m*a)

def Gram (V : Matrix ι ι ℝ) (a : ℝ) (X Y : ι → Space d) : Prop :=
  let t := ξ (Fintype.card ι) a
  (∀ i j, ⟪X i,X j⟫ = t * plus V i j) ∧
  (∀ i j, ⟪Y i,Y j⟫ = t * minus V i j) ∧
  (∀ i j, ⟪X i,Y j⟫ = -(t * proj ι i j))

lemma gram_equality (X Y : ι → Space d) :
    Gram V (2/(Fintype.card ι:ℝ)) X Y ↔ EqualityGram X Y (left V) (right V) := by
  by_cases hi : Nonempty ι
  · have hp : (Fintype.card ι:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
    have hξ : ξ (Fintype.card ι) (2/(Fintype.card ι:ℝ)) =
        (Fintype.card ι:ℝ) / ((Fintype.card ι:ℝ)+1) := by
      rw [ξ,mul_div_cancel₀ _ hp]; ring
    simp only [Gram,EqualityGram,hξ,← side_left,← side_right,side,proj,Matrix.add_apply,
      Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,avg_apply,Matrix.one_apply,one_div]
    constructor <;> rintro ⟨hx,hy,hxy⟩ <;>
      refine ⟨fun i j => ?_,fun i j => ?_,fun i j => ?_⟩ <;>
      first | rw [hx]; ring | rw [hy]; ring | rw [hxy]; ring
  · have := not_nonempty_iff.mp hi
    simp [Gram,EqualityGram]

lemma denominator (p : Admissible V a) (hm : 2 ≤ Fintype.card ι) :
    0 < (Fintype.card ι:ℝ) - 1 + (Fintype.card ι:ℝ)*a := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hm' : (2:ℝ) ≤ Fintype.card ι := by exact_mod_cast hm
  exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg (by positivity) p.nonneg)

/-- Proposition 4.1. The unmatched cross entries attain the ceiling. -/
theorem construction (p : Admissible V a) (hm : 2 ≤ Fintype.card ι)
    (hd : Fintype.card ι = d + 1) :
    a ≤ 2/(Fintype.card ι:ℝ) ∧ ∃ X Y : ι → Space d, Gram V a X Y ∧
      Code (Sum.elim X Y) (ceiling (Fintype.card ι) a) ∧
      ∀ i j, i ≠ j → ⟪X i,Y j⟫ = ceiling (Fintype.card ι) a := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let m : ℝ := Fintype.card ι
  have hm' : 0 < m := by unfold m; exact_mod_cast Fintype.card_pos
  have hden := denominator p hm
  have ht : 0 < ξ m a := div_pos hm' hden
  have h1 : ξ m a * (1 - m⁻¹ + a) = 1 := by
    unfold ξ
    change 0 < m - 1 + m*a at hden
    field_simp
  have h2 : ξ m a * m⁻¹ = ceiling m a := by
    rw [ξ,ceiling,div_mul_eq_mul_div,mul_inv_cancel₀ hm'.ne']
  obtain ⟨X,Y,hx,hxy,hy⟩ := realize_reciprocal hd (plus_psd p.symm p.row)
    (plus_row p.symm p.row) (minus_symm p.symm) (plus_mul_minus p.symm p.row)
    (mul_proj_of_centered (minus_row p.symm p.row)) ht.le
  have h3 (i j : ι) : ⟪X i,Y j⟫ ≤ ceiling m a := by
    rw [hxy,proj,Matrix.sub_apply,Matrix.one_apply,avg_apply,← h2]
    change -(ξ m a * ((if i = j then 1 else 0) - m⁻¹)) ≤ _
    split <;> linarith only [ht]
  refine ⟨p.bound,X,Y,⟨hx,hy,hxy⟩,⟨?_,?_⟩,?_⟩
  · rintro (i|i)
    · simpa only [Sum.elim_inl,hx,plus,proj,Matrix.sub_apply,Matrix.add_apply,Matrix.one_apply,
        if_true,avg_apply,p.hdiag,p.diag,sub_zero,m] using h1
    · simpa only [Sum.elim_inr,hy,minus,proj,Matrix.add_apply,Matrix.sub_apply,Matrix.one_apply,
        if_true,avg_apply,p.hdiag,p.diag,add_zero,m] using h1
  · rintro (i|i) (j|j) hij
    · have h : i ≠ j := by simpa using hij
      rw [Sum.elim_inl,Sum.elim_inl,hx,plus,proj,Matrix.sub_apply,Matrix.add_apply,
        Matrix.sub_apply,Matrix.one_apply,if_neg h,avg_apply,← h2]
      apply mul_le_mul_of_nonneg_left _ ht.le
      have hu := p.cap i j h
      simp only [div_eq_mul_inv] at hu
      unfold m
      linarith only [hu,neg_abs_le (V i j)]
    · exact h3 i j
    · rw [real_inner_comm]; exact h3 j i
    · have h : i ≠ j := by simpa using hij
      rw [Sum.elim_inr,Sum.elim_inr,hy,minus,proj,Matrix.add_apply,Matrix.add_apply,
        Matrix.sub_apply,Matrix.one_apply,if_neg h,avg_apply,← h2]
      apply mul_le_mul_of_nonneg_left _ ht.le
      have hu := p.cap i j h
      simp only [div_eq_mul_inv] at hu
      unfold m
      linarith only [hu,le_abs_self (V i j)]
  · intro i j hij
    rw [hxy,proj,Matrix.sub_apply,Matrix.one_apply,if_neg hij,avg_apply,← h2]
    ring

def center (X Y : ι → Space d) (i : ι) := (1/2:ℝ) • (X i + Y i)
def diff (X Y : ι → Space d) (i : ι) := (1/2:ℝ) • (X i - Y i)

lemma half {X Y : ι → Space d} (h : Gram V a X Y) (i j : ι) :
    let t := ξ (Fintype.card ι) a
    ⟪center X Y i,center X Y j⟫ = t * H V i j / 2 ∧
    ⟪center X Y i,diff X Y j⟫ = -(t * V i j / 2) ∧
    ⟪diff X Y i,diff X Y j⟫ = t * (proj ι i j + H V i j / 2) := by
  obtain ⟨hx,hy,hxy⟩ := h
  have hyx : ⟪Y i,X j⟫ = -(ξ (Fintype.card ι) a * proj ι i j) := by
    rw [real_inner_comm,hxy,proj_symm.apply i j]
  simp only [center,diff,real_inner_smul_left,real_inner_smul_right,
    inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,hx,hy,hxy,hyx,
    plus,minus,Matrix.add_apply,Matrix.sub_apply]
  exact ⟨by ring,by ring,by ring⟩

/-- Every reciprocal code satisfies the sharpness identity, including at zero gap. -/
theorem sharpness (p : Admissible V a) (hm : 2 ≤ Fintype.card ι)
    {X Y : ι → Space d} (h : Gram V a X Y) :
    let m : ℝ := Fintype.card ι
    let σ := ceiling m a
    (∀ i, ‖center X Y i‖^2 = (1 - (m-1)*σ)/2) ∧
      (∑ i, |‖center X Y i‖^2 - 1/(m+1)|) = m * (m-1) * (σ - 1/(m+1)) / 2 := by
  let m : ℝ := Fintype.card ι
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hm' : 2 ≤ m := by unfold m; exact_mod_cast hm
  have hden : 0 < m-1+m*a := denominator p hm
  have hσ : 1/(m+1) ≤ ceiling m a := by
    apply one_div_le_one_div_of_le hden
    have ha : a ≤ 2/m := p.bound
    linarith only [(le_div_iff₀ (by linarith : 0 < m)).mp ha]
  have hi (i : ι) : ‖center X Y i‖ ^ 2 = (1 - (m-1)*ceiling m a)/2 := by
    rw [← real_inner_self_eq_norm_sq,(half h i i).1,p.hdiag]
    change ξ m a * a / 2 = _
    rw [ξ,ceiling]
    field_simp
    ring
  have hd : (1 - (m-1)*ceiling m a)/2 - 1/(m+1) =
      -((m-1)*(ceiling m a - 1/(m+1))/2) := by
    have hmp : 0 < m+1 := by linarith
    field_simp
    ring
  refine ⟨hi,?_⟩
  change (∑ i, |‖center X Y i‖^2 - 1/(m+1)|) = m*(m-1)*(ceiling m a - 1/(m+1))/2
  simp only [hi,hd,abs_neg,abs_of_nonneg (div_nonneg
    (mul_nonneg (show 0 ≤ m-1 by linarith) (sub_nonneg.mpr hσ)) (by norm_num : (0:ℝ) ≤ 2)),
    sum_const,card_univ,nsmul_eq_mul]
  unfold m
  ring

end SC.Reciprocal
