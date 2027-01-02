import GraphSphericity.Lorentz.Combinations

/-!
# Both signs in a dependence

If all coefficients were positive, absorb them into the lifts. The
resulting Gram form is a weighted sum of squared differences. A second
dimension count gives nonconstant coefficients of square zero, by
killing the first and last coordinates and the sum of the coefficients.
-/

noncomputable section
namespace GS.Lorentz
open Finset EndStatement

variable {D : ℕ} {ι : Type} [Fintype ι] {v : ι → V D}

lemma relation (hn : D+3 ≤ Fintype.card ι) (v : ι → V D) :
    ∃ a : ι → ℝ, L v a = 0 ∧ ∃ i, a i ≠ 0 := by
  have hl : ¬ LinearIndependent ℝ v := by
    intro h
    have hh := h.fintype_card_le_finrank
    rw [dim] at hh
    omega
  simpa only [L,Fintype.linearCombination_apply] using Fintype.not_linearIndependent_iff.mp hl

private lemma energy (hz : ∑ i, v i = 0) (a : ι → ℝ) :
    (∑ i, ∑ j, (a i - a j)^2 * B (v i) (v j)) = -2 * B (L v a) (L v a) := by
  have h : L v 1 = 0 := by simpa [L,Fintype.linearCombination_apply] using hz
  calc
    _ = B (L v (fun i => a i ^ 2)) (L v 1) - 2*B (L v a) (L v a) +
        B (L v 1) (L v (fun i => a i ^ 2)) := by
      simp only [expand,mul_sum,← sum_sub_distrib,← sum_add_distrib,Pi.one_apply]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring
    _ = _ := by rw [h,B_zero,B_zero',zero_sub,add_zero,neg_mul]

private lemma no_zero_sum (hn : D+3 ≤ Fintype.card ι) (h : Off v) (hz : ∑ i, v i = 0) :
    False := by
  let u (i : ι) : V D := ((v i).1,1,T (v i))
  obtain ⟨a,ha,i,hi⟩ := relation hn u
  have h₁ : (L v a).1 = 0 := by
    have hh := congrArg (LinearMap.fst ℝ (Space D) (ℝ × ℝ)) ha
    simp only [L,Fintype.linearCombination_apply,map_sum,map_smul,map_zero] at hh
    change LinearMap.fst ℝ (Space D) (ℝ × ℝ) (L v a) = 0
    rw [Fintype.linearCombination_apply,map_sum]
    simp only [map_smul]
    exact hh
  have h₂ : T (L v a) = 0 := by
    have hh := congrArg T ha
    rw [T_L,T_zero] at hh
    rw [T_L]
    exact hh
  have h₃ : ∑ j, a j = 0 := by
    let k := (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ (Space D) (ℝ × ℝ))
    have hh := congrArg k ha
    simpa [L,Fintype.linearCombination_apply,k,u] using hh
  obtain ⟨j,hj⟩ : ∃ j, a i ≠ a j := by
    by_contra! he
    have hi' : 0 < (Fintype.card ι:ℝ) := Nat.cast_pos.mpr (by omega)
    have he' : ∑ j, a j = (Fintype.card ι:ℝ) * a i := by
      rw [sum_congr (s₁ := univ) (g := fun _ => a i) rfl (fun j _ => (he j).symm)]
      simp
    exact (mul_ne_zero hi'.ne' hi) (he'.symm.trans h₃)
  have hle (k l : ι) : (a k - a l)^2 * B (v k) (v l) ≤ 0 := by
    by_cases hk : k = l
    · simp [hk]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (h k l hk).le
  have ht : (∑ k, ∑ l, (a k - a l)^2 * B (v k) (v l)) < 0 :=
    sum_neg' (fun k _ => sum_nonpos fun l _ => hle k l)
      ⟨i,mem_univ _,sum_neg' (fun l _ => hle i l)
        ⟨j,mem_univ _,mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.mpr hj))
          (h i j (fun e => hj (congrArg a e)))⟩⟩
  rw [energy hz] at ht
  simp [B,h₁,h₂] at ht

lemma Off.has_negative (h : Off v) (hn : D+3 ≤ Fintype.card ι)
    {a : ι → ℝ} (ha : L v a = 0) (ha' : ∃ i, a i ≠ 0) : ∃ i, a i < 0 := by
  by_contra! hnn
  obtain ⟨j,hj⟩ := ha'
  have hp (i : ι) : 0 < a i := by
    by_contra! hi
    have he := le_antisymm hi (hnn i)
    have hh : B (L v a) (v i) < 0 := by
      rw [B_L]
      refine sum_neg' (fun k _ => ?_) ⟨j,mem_univ _,?_⟩
      · by_cases hk : k = i
        · simp [hk,he]
        exact mul_nonpos_of_nonneg_of_nonpos (hnn k) (h k i hk).le
      · exact mul_neg_of_pos_of_neg (lt_of_le_of_ne (hnn j) (Ne.symm hj))
          (h j i fun e => hj (e.symm ▸ he))
    simp [ha] at hh
  apply no_zero_sum (v := fun i => a i • v i) hn _ (by
    simpa only [L,Fintype.linearCombination_apply] using ha)
  intro i k hik
  rw [B_smul,B_smul']
  exact mul_neg_of_pos_of_neg (hp i) (mul_neg_of_pos_of_neg (hp k) (h i k hik))

/-- Every label can be omitted from a nonnegative representation of
the same timelike vector. -/
structure Witness (v : ι → V D) (X : V D) : Prop where
  neg : B X X < 0
  omitLabel : ∀ i, ∃ c : ι → ℝ, (∀ j, 0 ≤ c j) ∧ c i = 0 ∧ L v c = X

theorem Off.witness (h : Off v) (hn : D+3 ≤ Fintype.card ι) :
    ∃ X : V D, Witness v X := by
  obtain ⟨a,ha,ha'⟩ := relation hn v
  have hn' := h.has_negative hn ha ha'
  have hp' : ∃ i, 0 < a i := by
    simpa only [Pi.neg_apply,neg_lt_zero] using h.has_negative hn
      (a := -a) (by rw [map_neg,ha,neg_zero]) (by simpa)
  have he : L v (posPart a) = L v (negPart a) := by
    rw [← sub_eq_zero,← map_sub,← parts,ha]
  refine ⟨L v (posPart a),?_,fun i => ?_⟩
  · simpa only [he] using h.strict hp' hn'
  rcases omitted a i with hi | hi
  · exact ⟨_,pos_nn a,hi,rfl⟩
  · exact ⟨_,neg_nn a,hi,he.symm⟩

end GS.Lorentz
