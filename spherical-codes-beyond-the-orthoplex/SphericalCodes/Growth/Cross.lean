import SphericalCodes.Growth.Pairs

/-! # The contribution of pairs to exceptional rows -/

noncomputable section
namespace SC.Growth
open EndStatement Finset Real
open scoped RealInnerProductSpace

variable {d n m b : ℕ} {s δ : ℝ} {x : Fin n → Space d}

private lemma combination_le {r t : ℝ} {U : Fin m → Space d} {a : Fin m → ℝ}
    (ha : ∀ i, 0 ≤ a i) (ht : 0 ≤ t)
    (hd : ∀ i, ‖U i‖^2 ≤ r) (ho : ∀ i j, i ≠ j → ⟪U i, U j⟫ ≤ t) :
    ‖∑ i, a i • U i‖^2 ≤ r * (∑ i, a i ^ 2) + t * (∑ i, a i)^2 := by
  have hsum : ∑ i, ∑ j, ⟪a i • U i, a j • U j⟫ ≤
      ∑ i, ∑ j, ((if i = j then r * a i ^ 2 else 0) + t * (a i * a j)) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl, real_inner_self_eq_norm_sq]
      linarith only [mul_le_mul_of_nonneg_right (hd i) (sq_nonneg (a i)),
        mul_nonneg ht (sq_nonneg (a i))]
    · rw [if_neg hij]
      linarith only [mul_le_mul_of_nonneg_left (ho i j hij) (mul_nonneg (ha i) (ha j))]
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum]
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, ← mul_sum _ _ t,
    ← mul_sum _ _ r] at hsum
  rw [sq, sum_mul_sum]
  exact hsum

lemma sum_norm_le {r t : ℝ} {U : Fin m → Space d} (ht : 0 ≤ t)
    (hd : ∀ i, ‖U i‖^2 ≤ r) (ho : ∀ i j, i ≠ j → ⟪U i, U j⟫ ≤ t) :
    ‖∑ i, U i‖^2 ≤ r * m + t * m^2 := by
  simpa using combination_le (a := fun _ => 1) (fun _ => zero_le_one) ht hd ho

private lemma scalar_cross {A B : ℝ} (hA : 0 ≤ A) (hs : 0 < s) (hd : 0 < δ)
    (h : (s*A-B)^2 ≤ δ*B + s*A^2) :
    B ≤ δ + (2*s + √s)*A := by
  by_contra! hlt
  have h1 : √s*A < B := by linarith only [hlt, hd, mul_nonneg hs.le hA]
  have h2 : √s*A < B - δ - 2*s*A := by linarith only [hlt]
  have h5 : √s*A * (√s*A) < B * (B - δ - 2*s*A) :=
    (mul_le_mul_of_nonneg_right h1.le (by positivity)).trans_lt
      (mul_lt_mul_of_pos_left h2 (lt_of_le_of_lt (by positivity) h1))
  rw [← sq, mul_pow, sq_sqrt hs.le] at h5
  linarith only [h5, h, sq_nonneg (s*A)]

variable (P : Pairing x δ m b)

/-- The sum of squared gaps of exceptional labels from pair centers. -/
def cross (s : ℝ) := ∑ j, ∑ i, (s - ⟪P.Z j, P.U i⟫)^2

private lemma cross_row (h : Code x s) (hs : 0 < s) (hd : 0 < δ) (j : Fin b) :
    ∑ i, (s - ⟪P.Z j, P.U i⟫)^2 ≤ δ + (2*s+√s)*∑ i, (s - ⟪P.Z j, P.U i⟫) := by
  let a := fun i => s - ⟪P.Z j, P.U i⟫
  have ha (i) : 0 ≤ a i := (abs_nonneg _).trans (P.wz h i j)
  have h1 := combination_le ha hs.le
    (fun i => (center_bound P h i).trans (by linarith : δ / 2 ≤ δ)) (center_off P h)
  have h2 := abs_real_inner_le_norm (P.Z j) (∑ i, a i • P.U i)
  rw [code_norm (P.zcode h), one_mul] at h2
  have h3 := (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans h1
  have he : ⟪P.Z j, ∑ i, a i • P.U i⟫ = s * (∑ i, a i) - ∑ i, a i ^ 2 := by
    simp only [inner_sum, real_inner_smul_right, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by unfold a; ring
  rw [sq_abs, he] at h3
  exact scalar_cross (sum_nonneg fun _ _ => ha _) hs hd h3

lemma cross_all (h : Code x s) (hs : 0 < s) (hd : 0 < δ) :
    cross P s ≤ b*δ + (2*s+√s)*(b*m*s + ‖∑ j, P.Z j‖ * ‖∑ i, P.U i‖) := by
  have h1 := sum_le_sum (s := univ) fun j _ => cross_row P h hs hd j
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum _ _ (2*s+√s)] at h1
  have h2 := (abs_le.mp (abs_real_inner_le_norm (∑ j, P.Z j) (∑ i, P.U i))).1
  simp only [sum_inner, inner_sum] at h2
  rw [sum_comm] at h2
  apply h1.trans
  apply add_le_add le_rfl (mul_le_mul_of_nonneg_left _ (by positivity))
  linarith only [h2]

private lemma cross_scale {T u v b m : ℝ} (hT : 1 ≤ T) (hs : 0 < s) (hs' : s*T^6 ≤ 1)
    (hb : 0 ≤ b) (hm : 0 ≤ m) (hm' : m ≤ 2*T^8)
    (hv : 0 ≤ v) (hu' : u^2 ≤ m + s*m^2) (hv' : v^2 ≤ b + s*b^2) :
    (2*s+√s)*(b*m*s + v*u) ≤ 15*(b+T^6) / T := by
  have hT' : 0 < T := by linarith
  have h1 : m*s ≤ 2*T^2 := by
    linarith only [mul_le_mul_of_nonneg_right hm' hs.le,
      mul_le_mul_of_nonneg_right hs' (sq_nonneg T)]
  have h2 : u ≤ 3*T^5 := by
    apply le_of_sq_le_sq _ (by positivity)
    have hpow : T^8 ≤ T^10 := pow_le_pow_right₀ hT (by decide)
    linarith only [hu', hm', mul_le_mul h1 hm' hm (by positivity), hpow,
      show 0 ≤ T^10 by positivity]
  have h3 : v*T^3 ≤ b + T^6 := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hv' (by positivity : 0 ≤ T^6),
      mul_le_mul_of_nonneg_right hs' (sq_nonneg b), sq_nonneg (T^6),
      show 0 ≤ b*T^6 by positivity]
  have h4 : v*u ≤ 3*(b+T^6)*T^2 := by
    linarith only [mul_le_mul_of_nonneg_left h2 hv, mul_le_mul_of_nonneg_right h3 (sq_nonneg T)]
  have h5 : b*m*s + v*u ≤ 5*(b+T^6)*T^2 := by
    linarith only [h4, mul_le_mul_of_nonneg_left h1 hb, show 0 ≤ T^8 by positivity]
  have h6 : √s * T^3 ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow, sq_sqrt hs.le]
    linarith only [hs']
  have h7 : (2*s+√s)*T^3 ≤ 3 := by
    linarith only [h6, hs', mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hT (by decide : 3 ≤ 6)) hs.le]
  rw [le_div_iff₀ hT']
  linarith only [mul_le_mul_of_nonneg_right h7 (by positivity : 0 ≤ b+T^6),
    mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ (2*s+√s)*T)]

/-- Uniform estimate for T = d^(1/8). The two scales are T⁸ = d
and T⁶ = d^(3/4). -/
theorem cross_le (h : Code x s) (hs : 0 < s) (hd : 0 < δ) (hd' : δ ≤ 1)
    {T : ℝ} (hT : 1 ≤ T) (hs' : s*T^6 ≤ 1) (hm : (m:ℝ) ≤ 2*T^8) :
    cross P s ≤ b*δ + 15*(b+T^6) / T := by
  have hu : ‖∑ i, P.U i‖^2 ≤ m + s*m^2 := by
    simpa using sum_norm_le hs.le
      (fun i => (center_bound P h i).trans (by linarith : δ / 2 ≤ 1)) (center_off P h)
  have hv : ‖∑ j, P.Z j‖^2 ≤ b + s*b^2 := by
    simpa using sum_norm_le hs.le
      (fun i => show ‖P.Z i‖^2 ≤ 1 by simp [code_norm (P.zcode h)]) (P.zcode h).2
  exact (cross_all P h hs hd).trans (add_le_add le_rfl
    (cross_scale hT hs hs' (by positivity) (by positivity) hm (norm_nonneg _)
      hu hv))

end SC.Growth
