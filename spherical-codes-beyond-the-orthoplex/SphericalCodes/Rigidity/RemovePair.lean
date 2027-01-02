import SphericalCodes.Rigidity.Initial

/-! # Applying the circle lemma with one pair set aside -/
noncomputable section
namespace SC.Rigidity
open Finset EndStatement
open scoped InnerProductSpace
variable {d : ℕ}

lemma two_span (Y : Fin 2 → Space d) (hY : ∀ i, ⟪Y i,Y i⟫_ℝ = 1)
    (hn : ⟪Y 0,Y 1⟫_ℝ ≤ 0) (hp : 0 < 1 + ⟪Y 0,Y 1⟫_ℝ) :
    ∃ F : Submodule ℝ (Space d), Module.finrank ℝ F = 2 ∧
      ∀ w ∈ F, ∃ g : Fin 2 → ℝ, (∑ i, g i • Y i) = w ∧
        (∑ i, |g i|)^2 ≤ 2 / (1+⟪Y 0,Y 1⟫_ℝ) * ⟪w,w⟫_ℝ := by
  let L := Fintype.linearCombination ℝ Y
  have hl (g : Fin 2 → ℝ) :
      (1 + ⟪Y 0,Y 1⟫_ℝ) * (g 0 ^ 2 + g 1 ^ 2) ≤ ⟪L g,L g⟫_ℝ := by
    simp only [L, Fintype.linearCombination_apply, Fin.sum_univ_two,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hY, real_inner_comm (Y 0) (Y 1)]
    linarith only [mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg (g 0 - g 1))]
  have hi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    have h := hl g
    rw [hg, inner_zero_left] at h
    have h' := nonpos_of_mul_nonpos_right h hp
    funext i
    fin_cases i
    · change g 0 = 0; nlinarith [sq_nonneg (g 1)]
    · change g 1 = 0; nlinarith [sq_nonneg (g 0)]
  refine ⟨L.range,?_,fun w hw => ?_⟩
  · rw [LinearMap.finrank_range_of_inj hi, Module.finrank_pi, Fintype.card_fin]
  obtain ⟨g,rfl⟩ := hw
  refine ⟨g,(Fintype.linearCombination_apply ℝ Y g).symm,?_⟩
  rw [Fin.sum_univ_two, div_mul_eq_mul_div, le_div_iff₀ hp]
  have h : (|g 0| + |g 1|)^2 ≤ 2 * (g 0^2 + g 1^2) := by
    linarith only [sq_nonneg (|g 0| - |g 1|), sq_abs (g 0), sq_abs (g 1)]
  linarith only [hl g, mul_le_mul_of_nonneg_left h hp.le]

def removePair (i : Idx d) : (Fin d ⊕ Fin d) ⊕ Fin 2 → Idx d ⊕ Idx d :=
  Sum.elim (Sum.map i.succAbove i.succAbove)
    (fun j => if j = 0 then .inl i else .inr i)

lemma removePair_inj (i : Idx d) : Function.Injective (removePair i) := by
  intro a b h
  rcases a with (a|a)|a <;> rcases b with (b|b)|b <;>
    simp only [removePair, Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr] at h
  · exact congrArg (fun j => Sum.inl (Sum.inl j))
      (Fin.succAbove_right_injective (Sum.inl.inj h))
  · contradiction
  · split at h <;> simp [Fin.succAbove_ne] at h
  · contradiction
  · exact congrArg (fun j => Sum.inl (Sum.inr j))
      (Fin.succAbove_right_injective (Sum.inr.inj h))
  · split at h <;> simp [Fin.succAbove_ne] at h
  · split at h <;> simp [Fin.ne_succAbove] at h
  · split at h <;> simp [Fin.ne_succAbove] at h
  · fin_cases a <;> fin_cases b <;> simp_all

lemma pair_test (X Y : Idx d → Space d) (σ c : ℝ) (hσ : 0 < σ)
    (hσ' : ((d:ℝ)+100)*σ ≤ 1.001) (hc : 0.75 ≤ c)
    (h : Code (Sum.elim X Y) σ) (hclose : ∀ i, ⟪X i,Y i⟫_ℝ ≤ -c)
    (hsum : (∑ i, (1 + ⟪X i,Y i⟫_ℝ)) ≤ 147/2)
    (i : Idx d) (hp : 0 < 1 + ⟪X i,Y i⟫_ℝ) :
    0.0036 * (1 + ⟪X i,Y i⟫_ℝ) < 2 * σ ∧
    (0.999 ≤ c → 1 + ⟪X i,Y i⟫_ℝ < 512 * σ) := by
  let A := X ∘ i.succAbove
  let B := Y ∘ i.succAbove
  let Z := fun j => (Sum.elim X Y) (removePair i (.inr j))
  have hZ : Code (Sum.elim (Sum.elim A B) Z) σ := by
    have eq : Sum.elim (Sum.elim A B) Z = (Sum.elim X Y) ∘ removePair i := by
      funext j
      rcases j with (j|j)|j <;> rfl
    rw [eq]
    exact code_comp h (removePair_inj i)
  have hz : ⟪Z 0,Z 1⟫_ℝ = ⟪X i,Y i⟫_ℝ := by simp [Z,removePair]
  obtain ⟨F,hF,hrep⟩ := two_span Z (fun j => hZ.1 (.inr j))
    (by rw [hz]; linarith [hclose i]) (by rw [hz]; exact hp)
  have hu : (∑ j, (1 + ⟪A j,B j⟫_ℝ)) ≤ 147/2 := by
    rw [Fin.sum_univ_succAbove _ i] at hsum
    unfold A B
    simp only [Function.comp_apply]
    linarith only [hp,hsum]
  have hn := circle A B Z F σ c (2/(1+⟪Z 0,Z 1⟫_ℝ)) hσ hσ' hc
    (div_nonneg (by norm_num) (by rw [hz]; exact hp.le)) hZ
    (fun j => hclose (i.succAbove j)) hu (by omega) hrep
  rw [hz, div_mul_eq_mul_div] at hn
  exact ⟨(lt_div_iff₀ hp).mp hn.1,fun hc' => by linarith only [(lt_div_iff₀ hp).mp (hn.2 hc')]⟩

lemma all_close (X Y : Idx d → Space d) (σ : ℝ) (hσ : 0 < σ)
    (hσ' : ((d:ℝ)+100)*σ ≤ 1.001) (hsmall : σ ≤ 0.000001)
    (h : Code (Sum.elim X Y) σ) (hclose : ∀ i, 1 + ⟪X i,Y i⟫_ℝ ≤ 1/4)
    (hsum : (∑ i, (1 + ⟪X i,Y i⟫_ℝ)) ≤ 147/2) :
    ∀ i, 1 + ⟪X i,Y i⟫_ℝ < 512 * σ := by
  have h1 (i : Idx d) : ⟪X i,Y i⟫_ℝ ≤ -0.999 := by
    by_cases hp : 0 < 1 + ⟪X i,Y i⟫_ℝ
    · have h2 := (pair_test X Y σ 0.75 hσ hσ' le_rfl h
        (fun j => by linarith [hclose j]) hsum i hp).1
      linarith
    · linarith
  intro i
  by_cases hp : 0 < 1 + ⟪X i,Y i⟫_ℝ
  · exact (pair_test X Y σ 0.999 hσ hσ' (by norm_num) h h1 hsum i hp).2 le_rfl
  · linarith

end SC.Rigidity
