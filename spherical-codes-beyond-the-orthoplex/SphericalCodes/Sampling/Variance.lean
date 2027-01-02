import SphericalCodes.Sampling.Ordered.Moment

/-!
# Variance of the squared error in ordered sampling

Sorting preserves the sum of squared entries. Two entries using disjoint
sets of labels are independent. For a fixed entry there are at most
four times the sample size possible overlaps, counted with multiplicity.
-/

noncomputable section
namespace SC.Sampling.Ordered
open Kernel MeasureTheory ProbabilityTheory Filter Asymptotics

variable {n : ℕ} {v w : ℝ → ℝ → ℝ} {M : ℝ}

private def term (v : ℝ → ℝ → ℝ) (p : Fin n × Fin n) (x : Fin n → ℝ) : ℝ :=
  (sample v x p.1 p.2)^2

private lemma term_bound (hv : AEMeasurable (Function.uncurry v) (μ.prod μ))
    (hb : ∀ᵐ z ∂μ.prod μ, |v z.1 z.2| ≤ M) (p : Fin n × Fin n) :
    MemLp (term v p) 2 (law n) ∧
      variance (term v p) (law n) ≤ (M^2 / (n:ℝ)^2 / 2)^2 := by
  have hm : AEMeasurable (term v p) (law n) := by
    unfold term
    by_cases h : p.1 = p.2
    · simp only [sample,Matrix.of_apply,if_pos h]
      exact aemeasurable_const
    simp only [sample,Matrix.of_apply,if_neg h]
    exact ((hv.comp_quasiMeasurePreserving (pair h).quasiMeasurePreserving).div_const
      (n:ℝ)).pow_const 2
  have ht : ∀ᵐ x ∂law n, term v p x ∈ Set.Icc 0 (M^2 / (n:ℝ)^2) := by
    by_cases h : p.1 = p.2
    · exact Eventually.of_forall fun x => by
        simp only [term,sample,Matrix.of_apply,if_pos h,Set.mem_Icc]
        exact ⟨sq_nonneg _,by rw [zero_pow (by decide : 2 ≠ 0)]; positivity⟩
    filter_upwards [(pair h).quasiMeasurePreserving.ae hb] with x hx
    simp only [term,sample,Matrix.of_apply,if_neg h,div_pow]
    refine ⟨by positivity,div_le_div_of_nonneg_right ?_ (sq_nonneg _)⟩
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
  exact ⟨memLp_of_bounded ht hm.aestronglyMeasurable 2,
    by simpa only [sub_zero] using variance_le_sq_of_bounded ht hm⟩

private lemma disjoint_terms (hv : AEMeasurable (Function.uncurry v) (μ.prod μ))
    {p q : Fin n × Fin n} (a : p.1 ≠ q.1) (b : p.1 ≠ q.2)
    (c : p.2 ≠ q.1) (d : p.2 ≠ q.2) : IndepFun (term v p) (term v q) (law n) := by
  unfold term
  by_cases hp : p.1 = p.2
  · simp only [sample,Matrix.of_apply,if_pos hp,zero_pow (by decide : 2 ≠ 0)]
    exact indepFun_const_left 0 _
  by_cases hq : q.1 = q.2
  · simp only [sample,Matrix.of_apply,if_pos hq,zero_pow (by decide : 2 ≠ 0)]
    exact indepFun_const_right _ 0
  have hi : iIndepFun (fun i (x : Fin n → ℝ) => x i) (law n) :=
    iIndepFun_pi (X := fun _ => id) (μ := fun _ : Fin n => μ) (fun _ => aemeasurable_id)
  have hj := hi.indepFun_prodMk_prodMk (fun i => (coord i).measurable) _ _ _ _ a b c d
  have hf := (hv.div_const (n:ℝ)).pow_const 2
  simp only [sample,Matrix.of_apply,if_neg hp,if_neg hq]
  exact hj.comp₀ (pair hp).measurable.aemeasurable (pair hq).measurable.aemeasurable
    ((pair hp).map_eq.symm ▸ hf) ((pair hq).map_eq.symm ▸ hf)

/-- The bound requires only an essential bound on the kernel. In particular,
no diagonal values of a representative enter the estimate. -/
theorem variance_le (hv : AEMeasurable (Function.uncurry v) (μ.prod μ))
    (hb : ∀ᵐ z ∂μ.prod μ, |v z.1 z.2| ≤ M) (hn : 0 < n) :
    variance (fun x => hs (lift (sample v (sorted x))) ^ 2) (law n) ≤ M^4 / n := by
  let C := (M^2 / (n:ℝ)^2 / 2)^2
  have ht (p : Fin n × Fin n) : MemLp (term v p) 2 (law n) ∧
      variance (term v p) (law n) ≤ C := term_bound hv hb p
  have hsum (p : Fin n × Fin n) :
      ∑ q : Fin n × Fin n, covariance (term v p) (term v q) (law n) ≤ 4*n*C := by
    calc
      _ ≤ ∑ q : Fin n × Fin n, ((if p.1 = q.1 then C else 0) +
          (if p.1 = q.2 then C else 0) + (if p.2 = q.1 then C else 0) +
          (if p.2 = q.2 then C else 0)) := by
        refine Finset.sum_le_sum fun q _ => ?_
        by_cases h : p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2
        · obtain ⟨a,b,c,d⟩ := h
          simp only [if_neg a,if_neg b,if_neg c,if_neg d,add_zero]
          exact ((disjoint_terms hv a b c d).covariance_eq_zero (ht p).1 (ht q).1).le
        have hu : covariance (term v p) (term v q) (law n) ≤ C := by
          have h₀ := variance_nonneg (term v p - term v q) (law n)
          rw [variance_sub (ht p).1 (ht q).1] at h₀
          linarith only [h₀,(ht p).2,(ht q).2]
        have hc : 0 ≤ C := sq_nonneg _
        split_ifs <;> grind
      _ = _ := by
        have h (i : Fin n) : (∑ j : Fin n, ∑ _ : Fin n, if i = j then C else 0) = n*C := by
          rw [Finset.sum_comm]
          simp
        simp [Fintype.sum_prod_type,Finset.sum_add_distrib,h]
        ring
  have he (x : Fin n → ℝ) :
      hs (lift (sample v (sorted x))) ^ 2 = ∑ p : Fin n × Fin n, term v p x := by
    rw [permute,Fintype.sum_prod_type]
    rfl
  simp_rw [he]
  rw [variance_fun_sum (fun p => (ht p).1)]
  refine (Finset.sum_le_sum (fun p _ => hsum p)).trans_eq ?_
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul,C]
  field_simp
  ring

/-- The variance observation in the proof of Lemma 6.4 for the difference
of two sample matrices in their common ordering. -/
theorem variance_difference (hv : AEMeasurable (Function.uncurry v) (μ.prod μ))
    (hw : AEMeasurable (Function.uncurry w) (μ.prod μ))
    (hb : ∀ᵐ z ∂μ.prod μ, |v z.1 z.2 - w z.1 z.2| ≤ M) :
    (fun n => variance (fun x =>
      hs (lift (sample v (sorted x) - sample w (sorted x))) ^ 2) (law n))
      =O[atTop] (fun n : ℕ => 1/(n:ℝ)) := by
  refine IsBigO.of_bound (M^4) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he (x : Fin n → ℝ) :
      sample v x - sample w x = sample (fun s t => v s t - w s t) x := by
    ext i j
    by_cases h : i = j <;> simp [sample,h,sub_div]
  simp only [Real.norm_eq_abs,abs_of_nonneg (variance_nonneg _ _),
    abs_of_nonneg (by positivity : 0 ≤ 1/(n:ℝ)),he,← mul_div_assoc,mul_one]
  exact variance_le (v := fun s t => v s t - w s t) (hv.sub hw) hb hn

end SC.Sampling.Ordered
