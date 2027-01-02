import SphericalCodes.Affine.Simplex

/-! # Affine functions as code vectors -/
noncomputable section
namespace SC.Affine
open Module Finset
open scoped RealInnerProductSpace
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {q l : ℕ}
variable (e : Fin l ↪ K)

def value (a : K × K) (i : Fin l) : K := a.1 * e i + a.2

def line (a : K × K) : Ambient K l :=
  (-1 / √(l:ℝ)) • ∑ i, point (i,value e a i)

def agreements (a b : K × K) := (univ.filter fun i => value e a i = value e b i).card

omit [Fintype K] in
lemma at_most_one (a b : K × K) (hab : a ≠ b) : agreements e a b ≤ 1 := by
  rw [agreements, Finset.card_le_one]
  intro i hi j hj
  have hi' := (mem_filter.mp hi).2
  have hj' := (mem_filter.mp hj).2
  unfold value at hi' hj'
  have hz : (a.1 - b.1) * (e i - e j) = 0 := by linear_combination hi' - hj'
  rcases mul_eq_zero.mp hz with h | h
  · have hf := sub_eq_zero.mp h
    rw [hf] at hi'
    exact False.elim (hab (Prod.ext hf (add_left_cancel hi')))
  · exact e.injective (sub_eq_zero.mp h)

lemma point_line (hK : Fintype.card K = q) (hq : 3 ≤ q) (p : Fin l × K) (a : K × K) :
    ⟪point p,line e a⟫ = (-1 / √(l:ℝ)) *
      (((if p.2 = value e a p.1 then (q:ℝ) else 0) - 1) / ((q:ℝ)-1)) := by
  rw [line, scale_right, inner_sum, sum_eq_single p.1]
  · rw [point_inner hK hq]
    rcases p with ⟨x,y⟩
    simp
  · intro j _ hj
    have h : p ≠ (j, value e a j) := by
      intro hp
      exact hj (congrArg Prod.fst hp.symm)
    rw [point_inner hK hq, if_neg h, if_neg (Ne.symm hj)]
    simp
  · simp

lemma point_line_le (hK : Fintype.card K = q) (hq : 3 ≤ q) (hl : 2 ≤ l)
    (p : Fin l × K) (a : K × K) : ⟪point p,line e a⟫ ≤ alpha q l := by
  have hq' : 0 < (q:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < q by omega))
  have hl' : (0:ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  rw [point_line e hK hq, alpha]
  split <;> field_simp <;> linarith

lemma line_inner (hK : Fintype.card K = q) (hq : 3 ≤ q)
    (a b : K × K) :
    ⟪line e a,line e b⟫ = ((agreements e a b : ℝ)*q - l) / ((l:ℝ) * ((q:ℝ)-1)) := by
  conv_lhs =>
    lhs
    rw [line]
  rw [scale_left, sum_inner]
  simp only [point_line e hK hq, ← mul_sum, ← sum_div, sum_sub_distrib,
    ← sum_filter, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, agreements]
  rw [← mul_assoc, div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg l)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

lemma line_unit (hK : Fintype.card K = q) (hq : 3 ≤ q) (hl : 2 ≤ l)
    (a : K × K) : ⟪line e a,line e a⟫ = 1 := by
  have hq' : 0 < (q:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < q by omega))
  have hl' : (0:ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  rw [line_inner e hK hq, show agreements e a a = l by simp [agreements]]
  field_simp

lemma line_off (hK : Fintype.card K = q) (hq : 3 ≤ q)
    (a b : K × K) (hab : a ≠ b) : ⟪line e a,line e b⟫ ≤ beta q l := by
  have hq' : 0 < (q:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < q by omega))
  have hm : (agreements e a b : ℝ) ≤ 1 := by exact_mod_cast at_most_one e a b hab
  rw [line_inner e hK hq, beta]
  exact div_le_div_of_nonneg_right
    (by linarith only [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) q)]) (by positivity)

end SC.Affine
