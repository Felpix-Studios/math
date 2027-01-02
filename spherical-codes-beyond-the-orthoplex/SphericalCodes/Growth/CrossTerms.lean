import SphericalCodes.Growth.BlockRows

/-! # The three cross terms of Lemma 8.3 -/

noncomputable section
namespace SC.Growth
open EndStatement Spectral Finset Matrix Real
open scoped RealInnerProductSpace

variable {d n m b : ℕ} {s δ T : ℝ} {x : Fin n → Space d} (P : Pairing x δ m b)

private lemma gap_sum (h : Code x s) (hs : 0 < s) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hT : 1 ≤ T) (hs' : s*T^6 ≤ 1) (hm : (m:ℝ) ≤ 2*T^8) :
    cross P s ≤ b*δ + 15*b/T + 9*T^2*√(b:ℝ) := by
  have hp : 0 < T := by linarith
  let u := ‖∑ i, P.U i‖
  let v := ‖∑ j, P.Z j‖
  have hms : m*s ≤ 2*T^2 := by
    linarith only [mul_le_mul_of_nonneg_right hm hs.le,
      mul_le_mul_of_nonneg_right hs' (sq_nonneg T)]
  have hu : u ≤ 3*T^5 := by
    have h1 : u^2 ≤ m + s*m^2 := by
      simpa using sum_norm_le hs.le
        (fun i => (center_bound P h i).trans (by linarith : δ / 2 ≤ 1)) (center_off P h)
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [h1,hm,mul_le_mul hms hm (by positivity) (by positivity),
      pow_le_pow_right₀ hT (by decide : 8 ≤ 10), show 0 ≤ T^10 by positivity]
  have hv : v ≤ √(b:ℝ)+√s*b := by
    have h1 : v^2 ≤ b + s*b^2 := by
      simpa using sum_norm_le hs.le
        (fun i => show ‖P.Z i‖^2 ≤ 1 by simp [code_norm (P.zcode h)]) (P.zcode h).2
    apply le_of_sq_le_sq _ (by positivity)
    rw [add_sq,mul_pow,Real.sq_sqrt hs.le,Real.sq_sqrt (Nat.cast_nonneg b)]
    linarith only [h1,show 0 ≤ √(b:ℝ)*√s*b by positivity]
  have hr : √s*T^3 ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,Real.sq_sqrt hs.le]
    linarith only [hs']
  have hh : (2*s+√s)*T^3 ≤ 3 := by
    linarith only [hr,hs',mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hT (by decide : 3 ≤ 6)) hs.le]
  have hsum : b*m*s + v*u ≤ 5*b*T^2 + 3*T^5*√(b:ℝ) := by
    linarith only [mul_le_mul hv hu (norm_nonneg _) (by positivity),
      mul_le_mul_of_nonneg_left hms (Nat.cast_nonneg b),
      mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ b*T^2)]
  apply (cross_all P h hs hd).trans
  have hcoef : (2*s+√s)*(b*m*s+v*u) ≤ 15*b/T + 9*T^2*√(b:ℝ) := by
    refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2*s+√s)).trans ?_
    rw [mul_add]
    apply add_le_add
    · rw [le_div_iff₀ hp]
      linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg b)]
    · linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ T^2*√(b:ℝ))]
  exact (add_le_add le_rfl hcoef).trans_eq (add_assoc _ _ _).symm

/-- The two mixed Gram blocks and the exceptional-to-paired part of Z.
The last two entries of the summand account for both endpoints. -/
def crossTerms (s : ℝ) :=
  let Z := shift s (gram ℝ x)
  ∑ j, ∑ i, (⟪P.Z j,P.U i⟫^2 + ⟪P.Z j,P.W i⟫^2 +
    Z (P.e (.inr j)) (P.e (.inl (.inl i)))^2 +
    Z (P.e (.inr j)) (P.e (.inl (.inr i)))^2)

/-- The displayed estimate in Lemma 8.3. Here t = T² and √t = T. -/
theorem cross_terms (h : Code x s) (hs : 0 < s) (hs'' : s ≤ 1/2) (hd : 0 < δ)
    (hd' : δ ≤ 1) (hT : 1 ≤ T) (hs' : s*T^6 ≤ 1) (hm : (m:ℝ) ≤ 2*T^8) :
    crossTerms P s ≤ 300*(δ*b + T^2*√(b:ℝ) + b/T) := by
  let Z := shift s (gram ℝ x)
  have h1 (j : Fin b) (i : Fin m) :
      ⟪P.Z j,P.U i⟫^2 + ⟪P.Z j,P.W i⟫^2 +
        Z (P.e (.inr j)) (P.e (.inl (.inl i)))^2 +
        Z (P.e (.inr j)) (P.e (.inl (.inr i)))^2 ≤
      19*(s-⟪P.Z j,P.U i⟫)^2 + 2*s^2 := by
    have hc : Z (P.e (.inr j)) (P.e (.inl (.inl i)))^2 +
        Z (P.e (.inr j)) (P.e (.inl (.inr i)))^2 ≤ 16*(s-⟪P.Z j,P.U i⟫)^2 := by
      unfold Z
      rw [shift_offdiag _ _ (by simp),shift_offdiag _ _ (by simp),
        Pairing.U,real_inner_smul_right,inner_add_right]
      exact shift_cross hs'' (P.offZ h i true j) (P.offZ h i false j)
    have hw := pow_le_pow_left₀ (abs_nonneg _) (P.wz h i j) 2
    rw [sq_abs] at hw
    linarith only [hc,hw,sq_nonneg (2*s-⟪P.Z j,P.U i⟫)]
  have h2 := sum_le_sum (s:=univ) fun j _ => sum_le_sum (s:=univ) fun i _ => h1 j i
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum] at h2
  have hp : 0 < T := by linarith
  have hms : m*s ≤ 2*T^2 := by
    linarith only [mul_le_mul_of_nonneg_right hm hs.le,
      mul_le_mul_of_nonneg_right hs' (sq_nonneg T)]
  have he : b*m*s^2 ≤ 2*(b/T) := by
    rw [← mul_div_assoc,le_div_iff₀ hp]
    have h3 : s*T^3 ≤ 1 := (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hT (by decide : 3 ≤ 6)) hs.le).trans hs'
    linarith only [mul_le_mul_of_nonneg_right hms (by positivity : 0 ≤ b*s*T),
      mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg b)]
  have hc := gap_sum P h hs hd hd' hT hs' hm
  unfold crossTerms
  dsimp only
  unfold cross at hc
  rw [mul_div_assoc 15] at hc
  simp only [sum_add_distrib]
  unfold Z at h2
  linarith only [h2,hc,he,show 0 ≤ b/T by positivity,show 0 ≤ δ*b by positivity,
    show 0 ≤ T^2*√(b:ℝ) by positivity]

end SC.Growth
