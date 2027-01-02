import SphericalCodes.Sampling.Functional.Kernels
import SphericalCodes.Sampling.Uniform

/-! # Multiplying a sampled matrix by one further kernel

A single sample matrix omits its diagonal. Allow the resulting error
on that diagonal, then show that one multiplication absorbs it and
gives a uniform estimate over every entry.
-/

noncomputable section
namespace SC.Sampling
open Kernel MeasureTheory Filter Finset Matrix
open scoped Topology

variable {n : ℕ} {a d : ℝ → ℝ → ℝ} {A D C η ε : ℝ}

abbrev Arrays := (n : ℕ) → (Fin n → ℝ) → Mat n

def UniformApprox (U : Arrays) (a : ℝ → ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => law n {x | ∃ i j : Fin n,
    ε + (if i = j then C else 0) ≤ |n * U n x i j - a (x i) (x j)|}) atTop (𝓝 0)

lemma negligible_union {E F G : ∀ n : ℕ, Set (Fin n → ℝ)}
    (he : Tendsto (fun n => law n (E n)) atTop (𝓝 0))
    (hf : Tendsto (fun n => law n (F n)) atTop (𝓝 0))
    (hg : ∀ᶠ n in atTop, G n ⊆ E n ∪ F n) :
    Tendsto (fun n => law n (G n)) atTop (𝓝 0) := by
  have h := he.add hf
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => bot_le)
    (hg.mono fun n hn => (measure_mono hn).trans (measure_union_le _ _))

lemma approx_sample (ha : ∀ u v, |a u v| ≤ A) :
    UniformApprox (fun _ x => sample a x) a A := by
  intro ε he
  have h (n : ℕ) (x : Fin n → ℝ) (i j : Fin n) :
      |(n:ℝ) * sample a x i j - a (x i) (x j)| < ε + if i = j then A else 0 := by
    have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
    by_cases hij : i = j
    · simp only [sample,of_apply,if_pos hij,mul_zero,zero_sub,abs_neg]
      exact (ha _ _).trans_lt (lt_add_of_pos_left _ he)
    simp only [sample,of_apply,if_neg hij,mul_div_cancel₀ _ hn.ne',sub_self,abs_zero,add_zero,he]
  simp only [not_le.mpr (h _ _ _ _),exists_false,Set.ofPred_false,measure_empty]
  exact tendsto_const_nhds

private lemma product_error {M : Mat n} {x : Fin n → ℝ}
    (ha : ∀ u v, |a u v| ≤ A) (hd : ∀ u v, |d u v| ≤ D)
    (hC : 0 ≤ C) (he : 0 < η)
    (h : ∀ i j, |n * M i j - a (x i) (x j)| < η + if i = j then C else 0)
    (i j : Fin n) :
    |n * (M * sample d x) i j - (1/(n:ℝ)) * ∑ k, a (x i) (x k)*d (x k) (x j)| ≤
      η*D + (C*D + A*D)/n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hA := (abs_nonneg _).trans (ha 0 0)
  have hD := (abs_nonneg _).trans (hd 0 0)
  have err (k : Fin n) :
      |(n:ℝ)*(M i k * sample d x k j) - (1/n)*(a (x i) (x k) * d (x k) (x j))| ≤
        (η*D + (if i=k then C*D else 0) + (if k=j then A*D else 0))/n := by
    by_cases hkj : k = j
    · simp only [sample,of_apply,if_pos hkj,mul_zero,zero_sub,abs_neg,one_div,
        inv_mul_eq_div,abs_div,abs_mul,Nat.abs_cast]
      refine div_le_div_of_nonneg_right ?_ hn.le
      exact (mul_le_mul (ha _ _) (hd _ _) (abs_nonneg _) hA).trans
        (le_add_of_nonneg_left (by split <;> positivity))
    have ht : (n:ℝ)*(M i k * sample d x k j) - (1/n)*(a (x i) (x k) * d (x k) (x j)) =
        ((n*M i k - a (x i) (x k)) * d (x k) (x j))/n := by
      rw [sample,of_apply,if_neg hkj]
      ring
    rw [ht,abs_div,Nat.abs_cast,abs_mul,if_neg hkj,add_zero]
    refine div_le_div_of_nonneg_right ?_ hn.le
    refine (mul_le_mul (h i k).le (hd _ _) (abs_nonneg _) (by split <;> positivity)).trans_eq ?_
    split <;> ring
  rw [mul_apply,mul_sum,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => err k).trans_eq ?_)
  simp only [← sum_div,sum_add_distrib,sum_ite_eq,sum_ite_eq',mem_univ,↓reduceIte,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring


theorem UniformApprox.mul_sample {U : Arrays} (h : UniformApprox U a C) (hC : 0 ≤ C)
    (ha : Measurable (Function.uncurry a)) (hd : Measurable (Function.uncurry d))
    (hA : ∀ u v, |a u v| ≤ A) (hD : ∀ u v, |d u v| ≤ D) :
    UniformApprox (fun n x => U n x * sample d x) (compose a d) 0 := by
  intro ε he
  have hp := (abs_nonneg _).trans (hA 0 0)
  have hq := (abs_nonneg _).trans (hD 0 0)
  let η := ε / (4*(D+1))
  have hη : 0 < η := by unfold η; positivity
  have hηD : η*D ≤ ε/4 := by
    have ht : η * (4*(D+1)) = ε := div_mul_cancel₀ ε (by positivity)
    linarith
  let b := fun u v w => a u w * d w v
  have hb : Measurable (fun z : ℝ × ℝ × ℝ => b z.1 z.2.1 z.2.2) :=
    (ha.comp (measurable_fst.prodMk measurable_snd.snd)).mul
      (hd.comp (measurable_snd.snd.prodMk measurable_snd.fst))
  have hB (u v w : ℝ) : |b u v w| ≤ A*D := by
    rw [show b u v w = _ from rfl,abs_mul]
    exact mul_le_mul (hA _ _) (hD _ _) (abs_nonneg _) hp
  have ht : Tendsto (fun n : ℕ => (C*D + A*D)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine negligible_union (h η hη) (uniform b hb hB (half_pos he)) ?_
  filter_upwards [ht.eventually_lt_const (show 0 < ε/4 by positivity)] with n hn
  rintro x ⟨i,j,hij⟩
  by_contra hx
  have h₁ (i j : Fin n) : |n * U n x i j - a (x i) (x j)| < η + if i=j then C else 0 :=
    lt_of_not_ge fun hh => hx (.inl ⟨i,j,hh⟩)
  have h₂ : |(1/(n:ℝ)) * (∑ k, b (x i) (x j) (x k)) - compose a d (x i) (x j)| < ε/2 :=
    lt_of_not_ge fun hh => hx (.inr ⟨i,j,hh⟩)
  have h₃ := (abs_sub_le _ ((1/(n:ℝ)) * ∑ k, b (x i) (x j) (x k)) _).trans
    (add_le_add (product_error hA hD hC hη h₁ i j) h₂.le)
  simp only [ite_self,add_zero] at hij
  linarith only [h₃,hij,hn,hηD]

theorem approx_power (ha : Measurable (Function.uncurry a))
    (hd : Measurable (Function.uncurry d)) (hA : ∀ u v, |a u v| ≤ A)
    (hD : ∀ u v, |d u v| ≤ D) (k : ℕ) :
    UniformApprox (fun _ x => sample a x * sample d x ^ k)
      (powKer a d k) (if k=0 then A else 0) := by
  induction k with
  | zero =>
    simpa only [pow_zero,mul_one,powKer,↓reduceIte] using approx_sample hA
  | succ k ih =>
    have hc : 0 ≤ if k=0 then A else 0 := by
      split
      · exact (abs_nonneg _).trans (hA 0 0)
      exact le_rfl
    simpa only [pow_succ,← mul_assoc,powKer,Nat.succ_ne_zero,↓reduceIte] using
      ih.mul_sample hc (powKer_measurable ha hd k) hd (powKer_bound hA hD k) hD

theorem approx_monomial (ha : Measurable (Function.uncurry a))
    (hd : Measurable (Function.uncurry d)) (hA : ∀ u v, |a u v| ≤ A)
    (hD : ∀ u v, |d u v| ≤ D) (k : ℕ) :
    UniformApprox (fun _ x => sample a x * sample d x ^ k * (sample a x)ᵀ)
      (innerKer a d k) 0 := by
  have hc : 0 ≤ if k=0 then A else 0 := by
    split
    · exact (abs_nonneg _).trans (hA 0 0)
    exact le_rfl
  let b := fun u v => a v u
  have hb : Measurable (Function.uncurry b) := ha.comp measurable_swap
  have ht (n : ℕ) (x : Fin n → ℝ) : (sample a x)ᵀ = sample b x := by
    ext i j
    simp [sample,b,eq_comm]
  simp_rw [ht]
  exact (approx_power ha hd hA hD k).mul_sample hc (powKer_measurable ha hd k)
    hb (powKer_bound hA hD k) (fun u v => hA v u)

end SC.Sampling
