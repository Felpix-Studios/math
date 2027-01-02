import SphericalCodes.Path.Probability

/-!
# Simultaneous selection for the path

Count failed bounded-difference tests and add the squared deviation of
the cubic statistic, scaled by its permitted error. The average is less
than one, so a single choice satisfies every test.
-/

noncomputable section
namespace SC.Path
open Finset Filter

private lemma exponential {x : ℝ} (hx : 100 ≤ x) :
    2 * Real.exp (-(100 * Real.sqrt x * Real.sqrt (Real.log x))^2 / (2 * x * 16^2)) ≤
      2 / x^3 := by
  have hp : 0 < x := by linarith
  have hl := Real.log_nonneg (by linarith : 1 ≤ x)
  have he : -(100 * Real.sqrt x * Real.sqrt (Real.log x))^2 / (2 * x * 16^2) ≤
      -Real.log (x^3) := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hp.le,Real.sq_sqrt hl,Real.log_pow,
      div_le_iff₀ (by positivity)]
    push_cast
    linarith only [mul_nonneg hp.le hl]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [Real.exp_neg,Real.exp_log (by positivity),div_eq_mul_inv]

private lemma choose_row {m : ℕ} [NeZero m] (hm : 100 ≤ m) {ι : Type} [Fintype ι]
    (p : ZMod m → ℝ) (f : ι → Coins (ZMod m) → ℝ) (g : Coins (ZMod m) → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (hi : Fintype.card ι ≤ 10*m^2) {t : ℝ}
    (ht : ∀ i, avg p (fun w => if t ≤ |f i w - avg p (f i)| then 1 else 0) ≤ 2/(m:ℝ)^3)
    (hg : avg p (fun w => (g w - avg p g)^2) ≤ 10^8 * (m:ℝ)^2) :
    ∃ w, (∀ i, |f i w - avg p (f i)| ≤ t) ∧ |g w - avg p g| ≤ 10^6 * (m:ℝ) := by
  let fail := fun (i : ι) (w : Coins (ZMod m)) =>
    if t ≤ |f i w - avg p (f i)| then (1:ℝ) else 0
  have hpos (w : Coins (ZMod m)) (i : ι) : 0 ≤ fail i w := by
    unfold fail
    split <;> norm_num
  have hm' : (100:ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0:ℝ) < m := by linarith
  have hb : (∑ i, avg p (fail i)) ≤ 1/2 := by
    refine (sum_le_sum (s := univ) fun i _ => ht i).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    have hi' : (Fintype.card ι:ℝ) ≤ 10*(m:ℝ)^2 := by exact_mod_cast hi
    refine (mul_le_mul_of_nonneg_right hi' (by positivity : 0 ≤ 2/(m:ℝ)^3)).trans ?_
    field_simp
    linarith
  let r := 10^6 * (m:ℝ)
  let score (w : Coins (ZMod m)) := r^2 * (∑ i, fail i w) + (g w - avg p g)^2
  have hscore : avg p score < r^2 := by
    unfold score
    rw [avg_add,avg_mul,avg_sum]
    have h := mul_le_mul_of_nonneg_left hb (sq_nonneg r)
    unfold r at h ⊢
    linarith only [h,hg,sq_pos_of_pos hm₀]
  have hex : ∃ w, score w < r^2 := by
    by_contra! h
    exact hscore.not_ge (by simpa using avg_mono hp (f := fun _ => r^2) (g := score) h)
  obtain ⟨w,hw⟩ := hex
  unfold score at hw
  refine ⟨w,fun i => ?_,?_⟩
  · by_contra! h
    have ho : 1 ≤ ∑ j, fail j w := by
      have hle := single_le_sum (f := fun j => fail j w) (fun j _ => hpos w j) (mem_univ i)
      simpa only [fail,if_pos h.le] using hle
    linarith only [hw,mul_le_mul_of_nonneg_left ho (sq_nonneg r),sq_nonneg (g w - avg p g)]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    exact (le_add_of_nonneg_left
      (mul_nonneg (sq_nonneg r) (sum_nonneg (fun i _ => hpos w i)))).trans hw.le

/-- A common realization of all the tests and the cubic statistic. -/
theorem select : ∀ᶠ m : ℕ in atTop, ∀ [NeZero m] {ι : Type} [Fintype ι]
    (p : ZMod m → ℝ) (f : ι → Coins (ZMod m) → ℝ) (g : Coins (ZMod m) → ℝ),
    (∀ i, p i ∈ Set.Icc (0:ℝ) 1) → Fintype.card ι ≤ 10*m^2 →
    (∀ i j w, |f i (flip j w) - f i w| ≤ 16) →
    avg p (fun w => (g w - avg p g)^2) ≤ 10^8 * (m:ℝ)^2 →
    ∃ w, (∀ i, |f i w - avg p (f i)| ≤ 100 * Real.sqrt m * Real.sqrt (Real.log m)) ∧
      |g w - avg p g| ≤ 10^6 * (m:ℝ) := by
  filter_upwards [eventually_ge_atTop 100] with m hm
  intro _ ι _ p f g hp hi hf hg
  refine choose_row hm p f g hp hi (fun i => ?_) hg
  have hm' : (100:ℝ) ≤ m := by exact_mod_cast hm
  have hl := Real.log_pos (by linarith : 1 < (m:ℝ))
  have ht : 0 < 100 * Real.sqrt m * Real.sqrt (Real.log m) := by positivity
  have h := tail hp (f i) (by norm_num : (0:ℝ) < 16) ht
    (by rw [ZMod.card]; omega) (hf i)
  rw [ZMod.card] at h
  exact h.trans (exponential hm')

end SC.Path
