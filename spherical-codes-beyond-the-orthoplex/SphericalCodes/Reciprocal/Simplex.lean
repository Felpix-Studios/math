import SphericalCodes.Reciprocal.Optimal

/-!
# Sharpness of stability under arbitrary matchings

For a regular simplex and its negatives the opposite pairs have center
zero. In dimension at least four every other pair has squared center
length at least 3/8, so re-pairing cannot reduce the absolute error.
-/

noncomputable section
namespace SC.Reciprocal
open SC.Constructions SC.Rigidity EndStatement Filter
open scoped RealInnerProductSpace Topology

variable {d : ℕ}

private lemma signed_simplex (hd : 0 < d) :
    ∃ (x : Fin (2*d+2) → Space d) (e : Labels d), Code x (1/(d:ℝ)) ∧
      (∀ i j, ⟪x (e (.inl i)),x (e (.inr j))⟫ = if i = j then -1 else 1/(d:ℝ)) ∧
      ∀ a b, a ≠ b → ⟪x a,x b⟫ = -1 ∨ |⟪x a,x b⟫| = 1/(d:ℝ) := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  obtain ⟨z,hz⟩ := realize_centered (Fintype.card_fin (d+1))
    (proj_psd.smul (show (0:ℝ) ≤ ((d:ℝ)+1)/d by positivity)) (by
      intro i
      simp only [Matrix.smul_apply,smul_eq_mul,← Finset.mul_sum,proj_sum,mul_zero])
  have hg (i j : Idx d) : ⟪z i,z j⟫ = if i = j then 1 else -(1/(d:ℝ)) := by
    rw [hz,Matrix.smul_apply,smul_eq_mul,proj,Matrix.sub_apply,Matrix.one_apply,
      avg_apply,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    split <;> field_simp <;> ring
  let y := Sum.elim z (fun i => -z i)
  have hval : ∀ a b, a ≠ b → ⟪y a,y b⟫ = -1 ∨ |⟪y a,y b⟫| = 1/(d:ℝ) := by
    rintro (i|i) (j|j) hij <;> by_cases h : i = j <;>
      simp only [y,Sum.elim_inl,Sum.elim_inr,inner_neg_left,inner_neg_right,hg] <;>
      simp [h,abs_of_pos hp] at hij ⊢
  have hy : Code y (1/(d:ℝ)) := by
    constructor
    · rintro (i|i) <;> simp only [y,Sum.elim_inl,Sum.elim_inr,
        inner_neg_left,inner_neg_right,hg,if_true,neg_neg]
    intro a b hab
    rcases hval a b hab with h | h
    · rw [h]; linarith [one_div_pos.mpr hp]
    exact (le_abs_self _).trans_eq h
  let e : Labels d := Fintype.equivFinOfCardEq (by simp [Idx]; omega)
  refine ⟨y ∘ e.symm,e,code_comp hy e.symm.injective,?_,
    fun _ _ h => hval _ _ (e.symm.injective.ne h)⟩
  intro i j
  simp only [Function.comp_apply,Equiv.symm_apply_apply,y,Sum.elim_inl,
    Sum.elim_inr,inner_neg_right,hg]
  split <;> simp

/-- The opposite matching attains the coefficient 1/2. Every matching
has at least this much total error, with a uniform gap on each changed pair. -/
theorem simplex_sharpness (hd : 4 ≤ d) :
    ∃ (x : Fin (2*d+2) → Space d) (e : Labels d), Code x (1/(d:ℝ)) ∧
      (∀ i j, ⟪x (e (.inl i)),x (e (.inr j))⟫ = if i = j then -1 else 1/(d:ℝ)) ∧
      (∑ i, |defect x e i|) = m d * d * (1/(d:ℝ) - s d) / 2 ∧
      ∀ f : Labels d, m d * d * (1/(d:ℝ) - s d) / 2 ≤ ∑ i, |defect x f i| ∧
        ∀ i, defect x f i = -s d ∨ 5/24 ≤ defect x f i := by
  obtain ⟨x,e,hx,hg,hval⟩ := signed_simplex (show 0 < d by omega)
  have hd' : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := by linarith
  have hu : 1/(d:ℝ) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hd'
  have hs : s d ≤ 1/6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hsum : m d * d * (1/(d:ℝ) - s d) / 2 = m d * s d := by
    unfold s
    field_simp
    ring
  refine ⟨x,e,hx,hg,?_,?_⟩
  · simp only [defect,hg,if_true,add_neg_cancel,zero_div,zero_sub,abs_neg,
      abs_of_pos (s_pos d),sum_const_m,hsum]
  intro f
  have h (i : Idx d) : defect x f i = -s d ∨ 5/24 ≤ defect x f i := by
    unfold defect
    rcases hval (f (.inl i)) (f (.inr i)) (f.injective.ne (by simp)) with hi | hi
    · left; rw [hi]; ring
    right
    linarith only [(abs_le.mp hi.le).1,hu,hs]
  refine ⟨?_,h⟩
  rw [hsum,← sum_const_m]
  apply Finset.sum_le_sum
  intro i _
  rcases h i with hi | hi
  · rw [hi,abs_neg,abs_of_pos (s_pos d)]
  exact le_trans (by linarith only [hs,hi]) (le_abs_self _)

/-- Any coefficient tending to a value below 1/2 fails for every
sufficiently large dimension, even in an arbitrarily small stability window. -/
theorem stability_sharp {a : ℕ → ℝ} {c ε : ℝ} (ha : Tendsto a atTop (𝓝 c))
    (hc : c < 1/2) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∃ (τ : ℝ) (x : Fin (2*d+2) → Space d),
      0 < τ ∧ τ ≤ ε / m d ∧ Code x (s d + τ) ∧
      ∀ f : Labels d, a d * (m d * d * τ) < ∑ i, |defect x f i| := by
  have ht : Tendsto (fun d : ℕ => 2/(d:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4,ha.eventually (gt_mem_nhds hc),
    ht.eventually (gt_mem_nhds hε)] with d hd ha' hε'
  obtain ⟨x,_,hx,_,_,hf⟩ := simplex_sharpness hd
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hm : 0 < m d := zero_lt_one.trans_le (m_ge d)
  have hτ : 0 < 1/(d:ℝ) - s d := sub_pos.mpr (one_div_lt_one_div_of_lt hp (by linarith))
  refine ⟨1/(d:ℝ) - s d,x,hτ,?_,by rwa [add_sub_cancel],fun f => lt_of_lt_of_le ?_ (hf f).1⟩
  · rw [le_div_iff₀ hm]
    refine le_trans ?_ hε'.le
    unfold s m
    field_simp
    linarith
  rw [div_eq_inv_mul (_ * _ * _) 2,← one_div]
  exact mul_lt_mul_of_pos_right ha' (mul_pos (mul_pos hm hp) hτ)

end SC.Reciprocal
