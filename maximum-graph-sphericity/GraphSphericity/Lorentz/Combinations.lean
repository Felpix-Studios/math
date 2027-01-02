import GraphSphericity.Lorentz.Form

/-! # Pairings of linear combinations -/

noncomputable section
namespace GS.Lorentz
open Finset

variable {D : ℕ} {ι : Type} [Fintype ι]

abbrev L (v : ι → V D) := Fintype.linearCombination ℝ v

lemma B_L (v : ι → V D) (a : ι → ℝ) (x : V D) :
    B (L v a) x = ∑ i, a i * B (v i) x := by
  change dot x (L v a) = _
  rw [Fintype.linearCombination_apply,map_sum]
  simp only [map_smul,smul_eq_mul]
  rfl

lemma B_L' (v : ι → V D) (a : ι → ℝ) (x : V D) :
    B x (L v a) = ∑ i, a i * B x (v i) := by
  rw [B_comm,B_L]
  exact sum_congr rfl fun i _ => by rw [B_comm]

lemma T_L (v : ι → V D) (a : ι → ℝ) : T (L v a) = ∑ i, a i * T (v i) := by
  change time D (L v a) = _
  rw [Fintype.linearCombination_apply,map_sum]
  simp only [map_smul,smul_eq_mul]
  rfl

lemma expand (v : ι → V D) (a b : ι → ℝ) :
    B (L v a) (L v b) = ∑ i, ∑ j, a i * b j * B (v i) (v j) := by
  rw [B_L]
  simp only [B_L',mul_sum,mul_assoc]

section
omit [Fintype ι]

def posPart (a : ι → ℝ) : ι → ℝ := fun i => max (a i) 0
def negPart (a : ι → ℝ) : ι → ℝ := fun i => max (-a i) 0

lemma pos_nn (a : ι → ℝ) (i : ι) : 0 ≤ posPart a i := le_max_right _ _
lemma neg_nn (a : ι → ℝ) (i : ι) : 0 ≤ negPart a i := le_max_right _ _

lemma parts (a : ι → ℝ) : a = posPart a - negPart a := by
  funext i
  simp only [posPart,negPart,Pi.sub_apply]
  rcases le_total 0 (a i) with hi|hi
  · rw [max_eq_left hi,max_eq_right (neg_nonpos.mpr hi),sub_zero]
  · rw [max_eq_right hi,max_eq_left (neg_nonneg.mpr hi),zero_sub,neg_neg]

lemma omitted (a : ι → ℝ) (i : ι) : posPart a i = 0 ∨ negPart a i = 0 := by
  rcases le_total 0 (a i) with hi|hi
  · exact .inr (max_eq_right (neg_nonpos.mpr hi))
  · exact .inl (max_eq_right hi)

end

def Off (v : ι → V D) : Prop := ∀ i j, i ≠ j → B (v i) (v j) < 0

variable {v : ι → V D}

omit [Fintype ι] in
lemma Off.term (h : Off v) (a : ι → ℝ) (i j : ι) :
    posPart a i * negPart a j * B (v i) (v j) ≤ 0 := by
  by_cases he : i = j
  · subst j
    rcases omitted a i with hi|hi <;> simp [hi]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (pos_nn _ _) (neg_nn _ _)) (h i j he).le

lemma Off.cross (h : Off v) (a : ι → ℝ) :
    B (L v (posPart a)) (L v (negPart a)) ≤ 0 := by
  rw [expand]
  exact sum_nonpos fun i _ => sum_nonpos fun j _ => h.term a i j

lemma Off.strict (h : Off v) {a : ι → ℝ} (hp : ∃ i, 0 < a i) (hn : ∃ i, a i < 0) :
    B (L v (posPart a)) (L v (negPart a)) < 0 := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hn
  have hij : i ≠ j := fun he => hi.not_ge (he.symm ▸ hj.le)
  have h₁ : 0 < posPart a i := hi.trans_le (le_max_left _ _)
  have h₂ : 0 < negPart a j := (neg_pos.mpr hj).trans_le (le_max_left _ _)
  rw [expand]
  exact sum_neg' (fun k _ => sum_nonpos fun l _ => h.term a k l)
    ⟨i,mem_univ _,sum_neg' (fun l _ => h.term a i l)
      ⟨j,mem_univ _,mul_neg_of_pos_of_neg (mul_pos h₁ h₂) (h i j hij)⟩⟩

end GS.Lorentz
