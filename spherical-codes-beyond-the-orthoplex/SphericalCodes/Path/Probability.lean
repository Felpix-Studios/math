import SphericalCodes.Path.Law

/-! # Variance and concentration for independent biased coins

Average out one coordinate at a time. Each step removes one term from the
variance bound and contracts the squared differences in all other directions.
The same induction applied to an exponential gives bounded differences. -/

noncomputable section
namespace SC.Path
open Finset Function

variable {ι : Type} {p : ι → ℝ}

private def Depends (s : Finset ι) (f : Coins ι → ℝ) : Prop :=
  ∀ u v, (∀ i ∈ s, u i = v i) → f u = f v

private theorem Depends.const {f : Coins ι → ℝ} (hf : Depends ∅ f) :
    ∃ c, f = fun _ => c :=
  ⟨f (fun _ => false), funext fun w => hf w _ (by simp)⟩

variable [DecidableEq ι]

private theorem Depends.step {s : Finset ι} {i : ι} {f : Coins ι → ℝ}
    (hf : Depends (insert i s) f) (p : ι → ℝ) : Depends s (resample p i f) := by
  intro u v huv
  have h (b : Bool) : f (update u i b) = f (update v i b) := by
    apply hf
    intro j hj
    by_cases hji : j = i
    · simp [hji]
    simp only [update_of_ne hji, huv j ((mem_insert.mp hj).resolve_left hji)]
  simp only [resample, h]

private theorem diff_resample (p : ι → ℝ) {i j : ι} (h : j ≠ i)
    (f : Coins ι → ℝ) (w : Coins ι) :
    resample p i f (flip j w) - resample p i f w =
      resample p i (fun u => f (flip j u) - f u) w := by
  have comm (b : Bool) : update (flip j w) i b = flip j (update w i b) := by
    ext k
    by_cases hk : k = i
    · subst k
      simp [flip_of_ne h.symm]
    simp [flip, hk]
  simp only [resample, comm]
  ring

variable [Fintype ι]

private theorem diff_sq_le (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    {i j : ι} (h : j ≠ i) (f : Coins ι → ℝ) :
    avg p (fun w => (resample p i f (flip j w) - resample p i f w) ^ 2) ≤
      avg p (fun w => (f (flip j w) - f w) ^ 2) := by
  let d (u : Coins ι) := f (flip j u) - f u
  conv_rhs => rw [← avg_resample p i]
  apply avg_mono hp
  intro w
  rw [diff_resample p h]
  change (resample p i d w)^2 ≤ resample p i (fun u => (d u)^2) w
  unfold resample
  have hi : 0 ≤ 1 - p i := sub_nonneg.mpr (hp i).2
  nlinarith only [mul_nonneg (mul_nonneg (hp i).1 hi)
    (sq_nonneg (d (update w i true) - d (update w i false)))]

private theorem variance_step (p : ι → ℝ) (i : ι) (f : Coins ι → ℝ) :
    avg p (fun w => (f w - avg p f)^2) =
      p i * (1 - p i) * avg p (fun w => (f (flip i w) - f w)^2) +
      avg p (fun w => (resample p i f w - avg p (resample p i f))^2) := by
  rw [avg_resample, ← avg_mul, ← avg_add]
  conv_lhs => rw [← avg_resample p i]
  congr 1
  funext w
  cases h : w i <;> simp [resample, update_coin, h] <;> ring

private theorem variance_aux (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (s : Finset ι) (f : Coins ι → ℝ) (hf : Depends s f) :
    avg p (fun w => (f w - avg p f)^2) ≤
      ∑ i ∈ s, p i * (1 - p i) * avg p (fun w => (f (flip i w) - f w)^2) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    obtain ⟨c, rfl⟩ := hf.const
    simp
  | @insert i s hi ih =>
    rw [variance_step p i, sum_insert hi]
    refine add_le_add_right ((ih _ (hf.step p)).trans ?_) _
    refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (diff_sq_le hp ?_ f)
      (mul_nonneg (hp j).1 (sub_nonneg.mpr (hp j).2))
    exact ne_of_mem_of_not_mem hj hi

/-- Efron–Stein for independent Bernoulli variables, expressed using flips. -/
theorem variance_weighted (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (f : Coins ι → ℝ) :
    avg p (fun w => (f w - avg p f)^2) ≤
      ∑ i, p i * (1 - p i) * avg p (fun w => (f (flip i w) - f w)^2) :=
  variance_aux hp univ f fun _ _ h => congrArg f (funext fun i => h i (mem_univ i))

theorem variance (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (f : Coins ι → ℝ) :
    avg p (fun w => (f w - avg p f)^2) ≤
      ∑ i, avg p (fun w => (f (flip i w) - f w)^2) := by
  refine (variance_weighted hp f).trans (sum_le_sum fun i _ => ?_)
  apply mul_le_of_le_one_left
  · rw [← avg_const p 0]
    exact avg_mono hp fun _ => sq_nonneg _
  · nlinarith [sq_nonneg (p i - 1/2)]

open ProbabilityTheory MeasureTheory

/-- Hoeffding's lemma for an arbitrary two-point law. -/
private theorem coin_mgf {q a b C : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hab : |b - a| ≤ C) (s : ℝ) :
    let m := (1 - q) * a + q * b
    (1 - q) * Real.exp (s * (a - m)) + q * Real.exp (s * (b - m)) ≤
      Real.exp (C^2 * s^2 / 8) := by
  let X (u : Bool) := if u then b else a
  let ν := bernoulliMeasure true false ⟨q, hq⟩
  have hm : ∀ᵐ u ∂ν, X u ∈ Set.Icc (min a b) (min a b + C) := by
    refine ae_of_all _ fun u => ?_
    obtain ⟨h₀, h₁⟩ := abs_le.mp hab
    cases u <;> simp [X, Set.mem_Icc] <;> cases le_total a b with
      | inl h => rw [min_eq_left h]; linarith
      | inr h => rw [min_eq_right h]; linarith
  have h := (hasSubgaussianMGF_of_mem_Icc (measurable_of_finite X).aemeasurable hm).mgf_le s
  simp only [mgf, ν, integral_bernoulliMeasure, smul_eq_mul, X, if_false, if_true, Bool.false_eq_true,
    add_sub_cancel_left] at h
  simp [Real.norm_eq_abs, div_pow] at h
  dsimp only
  rw [add_comm, add_comm ((1 - q) * a), show C ^ 2 * s ^ 2 / 8 = C ^ 2 / 2 ^ 2 * s ^ 2 / 2 by ring]
  exact h

omit [Fintype ι] in
private theorem resample_exp (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (i : ι) (f : Coins ι → ℝ) {C : ℝ} (hb : ∀ w, |f (flip i w) - f w| ≤ C)
    (r d : ℝ) (w : Coins ι) :
    resample p i (fun u => Real.exp (r * (f u - d))) w ≤
      Real.exp (C^2 * r^2 / 8) * Real.exp (r * (resample p i f w - d)) := by
  let a := f (update w i false)
  let b := f (update w i true)
  let m := (1 - p i) * a + p i * b
  have hab : |b - a| ≤ C := by
    cases h : w i <;> simp [a, b, update_coin, h]
    · exact hb w
    · rw [abs_sub_comm]; exact hb w
  change (1 - p i) * Real.exp (r * (a - d)) + p i * Real.exp (r * (b - d)) ≤
    Real.exp (C^2 * r^2 / 8) * Real.exp (r * (m - d))
  rw [show r * (a - d) = r * (a - m) + r * (m - d) by ring,
    show r * (b - d) = r * (b - m) + r * (m - d) by ring,
    Real.exp_add, Real.exp_add, ← mul_assoc, ← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (coin_mgf (hp i) hab r) (Real.exp_nonneg _)

omit [Fintype ι] in
private theorem resample_diff_le (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    {i j : ι} (h : j ≠ i) (f : Coins ι → ℝ) {C : ℝ}
    (hb : ∀ w, |f (flip j w) - f w| ≤ C) (w : Coins ι) :
    |resample p i f (flip j w) - resample p i f w| ≤ C := by
  rw [diff_resample p h]
  unfold resample
  have hi := sub_nonneg.mpr (hp i).2
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hi, abs_of_nonneg (hp i).1]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hb _) hi)
    (mul_le_mul_of_nonneg_left (hb _) (hp i).1)).trans_eq (by ring)

private theorem mgf_aux (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (C : ι → ℝ) (r : ℝ) (s : Finset ι) (f : Coins ι → ℝ) (hf : Depends s f)
    (hb : ∀ i ∈ s, ∀ w, |f (flip i w) - f w| ≤ C i) :
    avg p (fun w => Real.exp (r * (f w - avg p f))) ≤
      Real.exp ((∑ i ∈ s, (C i)^2) * r^2 / 8) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    obtain ⟨c, rfl⟩ := hf.const
    simp
  | @insert i s hi ih =>
    rw [sum_insert hi, add_mul, add_div, Real.exp_add]
    conv_lhs => rw [← avg_resample p i]
    refine (avg_mono hp (resample_exp hp i f (hb i (mem_insert_self _ _)) r (avg p f))).trans ?_
    rw [avg_mul, ← avg_resample p i f]
    refine mul_le_mul_of_nonneg_left (ih _ (hf.step p) ?_) (Real.exp_nonneg _)
    exact fun j hj => resample_diff_le hp (ne_of_mem_of_not_mem hj hi) f
      (hb j (mem_insert_of_mem hj))

/-- Bounded differences with a separate bound for every coin. -/
theorem bounded_differences (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (f : Coins ι → ℝ) {C : ι → ℝ} {t : ℝ}
    (hc : 0 < ∑ i, (C i)^2) (ht : 0 < t)
    (hb : ∀ i w, |f (flip i w) - f w| ≤ C i) :
    avg p (fun w => if t ≤ |f w - avg p f| then 1 else 0) ≤
      2 * Real.exp (-2 * t^2 / ∑ i, (C i)^2) := by
  let B := ∑ i, (C i)^2
  let r := 4 * t / B
  have hr : 0 < r := div_pos (by positivity) hc
  have hm (s : ℝ) : avg p (fun w => Real.exp (s * (f w - avg p f))) ≤
      Real.exp (B * s^2 / 8) :=
    mgf_aux hp C s univ f (fun _ _ h => congrArg f (funext fun i => h i (mem_univ i)))
      (fun i _ => hb i)
  have hpoint (w : Coins ι) :
      (if t ≤ |f w - avg p f| then 1 else 0) * Real.exp (r * t) ≤
        Real.exp (r * (f w - avg p f)) + Real.exp (-r * (f w - avg p f)) := by
    split
    · next h =>
      rw [one_mul]
      rcases le_abs.mp h with h | h
      · exact le_add_of_le_of_nonneg
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hr.le)) (Real.exp_nonneg _)
      · rw [neg_mul, ← mul_neg]
        exact le_add_of_nonneg_of_le (Real.exp_nonneg _)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hr.le))
    · rw [zero_mul]
      positivity
  apply le_of_mul_le_mul_right _ (Real.exp_pos (r * t))
  rw [← avg_mul_right]
  refine (avg_mono hp hpoint).trans ?_
  rw [avg_add]
  refine (add_le_add (hm r) (hm (-r))).trans_eq ?_
  have hB : 0 < B := hc
  have he : B * r^2 / 8 = -2 * t^2 / B + r * t := by
    unfold r
    field_simp
    ring
  rw [neg_sq, he, Real.exp_add, ← two_mul, ← mul_assoc]

theorem tail (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (f : Coins ι → ℝ)
    {C t : ℝ} (hc : 0 < C) (ht : 0 < t) (hn : 0 < Fintype.card ι)
    (hb : ∀ i w, |f (flip i w) - f w| ≤ C) :
    avg p (fun w => if t ≤ |f w - avg p f| then 1 else 0) ≤
      2 * Real.exp (-t^2 / (2 * (Fintype.card ι : ℝ) * C^2)) := by
  have hn' : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast hn
  have h := bounded_differences hp f (C := fun _ => C)
    (by simp only [sum_const, card_univ, nsmul_eq_mul]; positivity) ht hb
  simp only [sum_const, card_univ, nsmul_eq_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  field_simp
  nlinarith [sq_nonneg t]

end SC.Path
