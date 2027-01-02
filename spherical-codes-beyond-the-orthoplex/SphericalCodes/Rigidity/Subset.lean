import SphericalCodes.Rigidity.Initial

/-! # The circle lemma for arbitrary disjoint pairs in the original code -/
noncomputable section
namespace SC.Rigidity
open Finset EndStatement
open scoped InnerProductSpace
variable {d n b : ℕ} {c C : ℝ} {x : Fin (2*d+2) → Space d}

private lemma scale (d : ℕ) : ((d:ℝ)+2) * s d ≤ 1.00000000001 := by
  rw [s,mul_one_div_cancel (by positivity)]
  norm_num

private lemma count (e : (Fin n ⊕ Fin n) ↪ Fin (2*d+2)) : n ≤ d+1 := by
  have h := Fintype.card_le_of_injective e e.injective
  simp only [Fintype.card_sum,Fintype.card_fin] at h
  omega

/-- Both endpoints realize the full row minimum. Unselected labels contribute
nonnegative defects, even if they too have close partners. -/
theorem subset_sum (hd : 10^6 ≤ d) (h : Code x (s d))
    (e : (Fin n ⊕ Fin n) ↪ Fin (2*d+2)) (hc : 0.75 ≤ c)
    (hclose : ∀ i, ⟪x (e (.inl i)),x (e (.inr i))⟫_ℝ ≤ -c) :
    (∑ i, (1 + ⟪x (e (.inl i)),x (e (.inr i))⟫_ℝ)) ≤ 147/2 := by
  have hs : s d < 1/8 := by linarith [small_ceiling hd (s_pos d) (scale d)]
  have hmin (i j : Fin (2*d+2)) (hij : ⟪x i,x j⟫_ℝ ≤ -c) :
      defect x i = 1 + ⟪x i,x j⟫_ℝ :=
    partner_min h hs (le_refl (1/4)) (by linarith)
  have hleft (i : Fin n) := hmin _ _ (hclose i)
  have hright (i : Fin n) :
      defect x (e (.inr i)) = 1 + ⟪x (e (.inl i)),x (e (.inr i))⟫_ℝ := by
    rw [real_inner_comm]
    exact hmin _ _ (by rw [real_inner_comm]; exact hclose i)
  have hu : (∑ i, defect x (e i)) ≤ 147 := by
    rw [← sum_image e.injective.injOn]
    exact (sum_le_univ_sum_of_nonneg (defect_nonneg h)).trans
      (charge_bound hd (s_pos d) (scale d) h).2
  simp only [Fintype.sum_sum_type,hleft,hright] at hu
  linarith only [hu]

/-- The reciprocal weights of Lemma 3.3, with βᵢ = s − aᵢ ⋅ bᵢ. -/
theorem subset_reciprocal (hd : 10^6 ≤ d) (h : Code x (s d))
    (e : (Fin n ⊕ Fin n) ↪ Fin (2*d+2)) (hc : 0.75 ≤ c)
    (hclose : ∀ i, ⟪x (e (.inl i)),x (e (.inr i))⟫_ℝ ≤ -c) :
    let T := ∑ i, 1 / (s d - ⟪x (e (.inl i)),x (e (.inr i))⟫_ℝ)
    T ≤ (n:ℝ) + 147/(2*c) ∧ s d * T ≤ 1.001 := by
  let a (i : Fin n) := ⟪x (e (.inl i)),x (e (.inr i))⟫_ℝ
  have hc' : 0 < c := by linarith
  have hu (i : Fin n) : 1 / (s d - a i) ≤ 1 + (1 + a i)/c := by
    have ha : 0 ≤ 1 + a i :=
      (defect_nonneg h _).trans (defect_le x (e (.inl i)) (e (.inr i)))
    have hb : c ≤ s d - a i := by unfold a; linarith [hclose i,s_pos d]
    rw [div_le_iff₀ (hc'.trans_le hb)]
    linarith only [s_pos d, mul_le_mul_of_nonneg_left hb (div_nonneg ha hc'.le),
      div_mul_cancel₀ (1 + a i) hc'.ne']
  have ht : (∑ i, 1 / (s d - a i)) ≤ (n:ℝ) + 147/(2*c) := by
    refine (sum_le_sum (s := univ) fun i _ => hu i).trans ?_
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
      ← sum_div,← div_div]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (subset_sum hd h e hc hclose) hc'.le)
  refine ⟨ht,?_⟩
  rw [mul_comm]
  have hf : 147 / (2*c) ≤ 100 := by rw [div_le_iff₀ (by positivity)]; linarith
  exact (mul_le_mul_of_nonneg_right (ht.trans (add_le_add le_rfl hf)) (s_pos d).le).trans
    (circle_ceiling (s_pos d) (scale d) (small_ceiling hd (s_pos d) (scale d)) (count e))

/-- Lemma 3.3. The embedding selects disjoint pairs and any other columns
used for the representation. It need not exhaust the original labels. -/
theorem circle_subset (hd : 10^6 ≤ d) (h : Code x (s d))
    (e : ((Fin n ⊕ Fin n) ⊕ Fin b) ↪ Fin (2*d+2)) (hc : 0.75 ≤ c)
    (hclose : ∀ i, ⟪x (e (.inl (.inl i))),x (e (.inl (.inr i)))⟫_ℝ ≤ -c)
    (F : Submodule ℝ (Space d)) (hdim : d + 2 ≤ n + Module.finrank ℝ F)
    (hrep : ∀ z ∈ F, ∃ g : Fin b → ℝ, (∑ j, g j • x (e (.inr j))) = z ∧
      (∑ j, |g j|) ≤ C * ‖z‖) :
    0.06 < C * Real.sqrt (s d) ∧ (0.999 ≤ c → 1/16 < C * Real.sqrt (s d)) := by
  let f : (Fin n ⊕ Fin n) ↪ Fin (2*d+2) :=
    ⟨e ∘ Sum.inl,e.injective.comp Sum.inl_injective⟩
  let X (i : Fin n) := x (f (.inl i))
  let X' (i : Fin n) := x (f (.inr i))
  let Y (j : Fin b) := x (e (.inr j))
  have hh : Code (Sum.elim (Sum.elim X X') Y) (s d) := by
    have he : Sum.elim (Sum.elim X X') Y = x ∘ e := by
      funext i
      rcases i with (i | i) | i <;> rfl
    rw [he]
    exact code_comp h e.injective
  have hs := circle_ceiling (s_pos d) (scale d) (small_ceiling hd (s_pos d) (scale d)) (count f)
  have hr (z : Space d) (hz : z ∈ F) : ∃ g : Fin b → ℝ, (∑ j, g j • Y j) = z ∧
      (∑ j, |g j|)^2 ≤ (max C 0)^2 * ⟪z,z⟫_ℝ := by
    obtain ⟨g,hg,hu⟩ := hrep z hz
    refine ⟨g,hg,?_⟩
    rw [real_inner_self_eq_norm_sq,← mul_pow]
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _)
      (hu.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))) 2
  have hp := circle X X' Y F (s d) c ((max C 0)^2) (s_pos d) hs hc (sq_nonneg _)
    hh hclose (subset_sum hd h f hc hclose) hdim hr
  have hC : 0 ≤ C := by
    by_contra! hneg
    have hm := hp.1
    rw [max_eq_right hneg.le] at hm
    norm_num at hm
  rw [max_eq_left hC] at hp
  have hpos := mul_nonneg hC (Real.sqrt_nonneg (s d))
  constructor
  · apply lt_of_pow_lt_pow_left₀ 2 hpos
    rw [mul_pow,Real.sq_sqrt (s_pos d).le]
    linarith only [hp.1]
  · intro hc'
    apply lt_of_pow_lt_pow_left₀ 2 hpos
    rw [mul_pow,Real.sq_sqrt (s_pos d).le]
    linarith only [hp.2 hc']

end SC.Rigidity
