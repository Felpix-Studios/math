import SphericalCodes.Path.Defs

/-!
# A bias with the prescribed cubic

Two consecutive radii of the alternating patch have opposite signs.
Every complete group therefore cancels throughout the walk, except
possibly the group currently being reversed. Rescale the patch by a
positive factor to set the cubic exactly.
-/

noncomputable section
namespace SC.Path
open Constructions Constructions.Offsets Filter

private lemma patch_prefix {m k : ℕ} [NeZero m] (hk : 4*k < m)
    {M : ℝ} (hM : |M| ≤ 1) (n : ℕ) :
    |∑ x : ZMod m, raw (M • patch k) n x| ≤ 4 := by
  have hi (x : ZMod m) (_ : x ∈ Finset.univ) : idx x ∈ Finset.range (m+n+2) := by
    have := idx_bound x
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hi,Finset.sum_eq_single ((n+1)/2)]
  · have hg : ((group m ((n+1)/2)).card : ℝ) ≤ 4 := by exact_mod_cast group_size _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((sum_bound (c := 1) ?_).trans ?_)
    · intro x _
      have h : |M * patch k x| ≤ 1 := by
        rw [abs_mul]
        exact mul_le_one₀ hM (abs_nonneg _) (patch_abs x)
      unfold raw
      split <;> simpa only [abs_neg,Pi.smul_apply,smul_eq_mul] using h
    · rw [mul_one]
      exact hg
  · intro j _ hj
    by_cases h : j ≤ k
    · rw [← group_sum_zero (fun _ => if 2*j ≤ n then -M else M) (show 4*j < m by omega)]
      apply Finset.sum_congr rfl
      intro x hx
      have hx' : idx x = j := (Finset.mem_filter.mp hx).2
      have hr : radius x ≤ n ↔ 2*j ≤ n := by unfold idx at hx'; omega
      simp only [raw,hr,Pi.smul_apply,smul_eq_mul,patch,hx',if_pos h,labeled]
      split <;> ring
    · apply Finset.sum_eq_zero
      intro x hx
      simp [raw,patch,(Finset.mem_filter.mp hx).2,h]
  · simp only [Finset.mem_range]
    omega

private lemma bias_scale {t p : ℝ} (ht : 100 ≤ t) (hp : t^20 ≤ 1024*p) :
    ∃ M : ℝ, 0 < M ∧ M ≤ 1 ∧ t^10*M^2 ≤ t^5 ∧ t^10*M ≤ 100*t^7 ∧ M^3*p = t^11/4 := by
  have ht' : 0 < t := by linarith
  have hp' : 0 < p := by linarith [pow_pos ht' 20]
  let M := (t^11/4/p)^((1:ℝ)/3)
  have hm : 0 < M := by unfold M; positivity
  have he : M^3*p = t^11/4 := by
    unfold M
    rw [← Real.rpow_mul_natCast (by positivity),show (1:ℝ)/3 * (3:ℕ) = 1 by norm_num,
      Real.rpow_one,div_mul_cancel₀ _ hp'.ne']
  have hb : M*t^3 ≤ 10 := by
    apply le_of_pow_le_pow_left₀ (show (3:ℕ) ≠ 0 by decide) (by norm_num)
    apply le_of_mul_le_mul_right _ hp'
    rw [show (M*t^3)^3*p = t^9*(M^3*p) by ring,he]
    linarith
  refine ⟨M,hm,?_,?_,?_,he⟩
  · apply le_of_mul_le_mul_right _ (show 0 < t^3 by positivity)
    linarith only [hb, pow_le_pow_left₀ (by norm_num) ht 3]
  · have h : (M*t^3)^2 ≤ t := (pow_le_pow_left₀ (by positivity) hb 2).trans
      (by linarith only [ht])
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ t^4 by positivity)]
  · linarith only [mul_le_mul_of_nonneg_left (hb.trans (by norm_num : (10:ℝ) ≤ 100))
      (show 0 ≤ t^7 by positivity)]

/-- The alternating patch attains the cubic required at the positive
endpoint. Reversing all radii gives the negative endpoint. -/
theorem choose_bias :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], ∃ (a : ZMod m → ℝ) (M : ℝ),
      sym a ∧ a 0 = 0 ∧ (∀ x, |a x| ≤ M) ∧ M ≤ 1 ∧
      (m:ℝ)*M^2 ≤ Real.sqrt m ∧ (m:ℝ)*M ≤ 100*(m:ℝ)^((7:ℝ)/10) ∧
      (∀ n : ℕ, |∑ x, raw a n x| ≤ 10) ∧ cubic a = (m:ℝ)^((11:ℝ)/10)/4 := by
  have hu : Tendsto (fun m : ℕ => (m:ℝ)^((1:ℝ)/10)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 32,hu.eventually (eventually_ge_atTop 100)] with m hm ht
  intro _
  let t := (m:ℝ)^((1:ℝ)/10)
  have h₅ : t^5 = Real.sqrt m := by
    unfold t
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have h₇ : t^7 = (m:ℝ)^((7:ℝ)/10) := by
    unfold t
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have h₁₀ : t^10 = m := by
    unfold t
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have h₁₁ : t^11 = (m:ℝ)^((11:ℝ)/10) := by
    unfold t
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  let k := m/16
  have hk : 8*k < m := by unfold k; omega
  have hkm : (m:ℝ) ≤ 32*k := by exact_mod_cast (show m ≤ 32*k by unfold k; omega)
  have hp : t^20 ≤ 1024 * cubic (patch k : ZMod m → ℝ) := by
    rw [show t^20 = (t^10)^2 by ring,h₁₀]
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) hkm 2,patch_cubic hk]
  obtain ⟨M,hM,h1,h2,h3,h4⟩ := bias_scale ht hp
  rw [h₁₀,h₅] at h2
  rw [h₁₀,h₇] at h3
  rw [h₁₁] at h4
  refine ⟨M • patch k,M,(patch_even m k).smul _,by simp [patch],?_,h1,h2,h3,?_,?_⟩
  · intro x
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hM]
    exact mul_le_of_le_one_right hM.le (patch_abs x)
  · intro n
    exact (patch_prefix (show 4*k < m by omega) (by rwa [abs_of_pos hM]) n).trans (by norm_num)
  · rw [cubic,smul_cv,cv_smul,smul_dotProduct,dotProduct_smul,dotProduct_smul]
    unfold cubic at h4
    simp only [smul_eq_mul]
    linarith only [h4]

end SC.Path
