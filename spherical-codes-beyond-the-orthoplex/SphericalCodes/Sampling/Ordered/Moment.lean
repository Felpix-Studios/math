import SphericalCodes.Sampling.Ordered.Quantiles
import SphericalCodes.Kernel.Hilbert
import SphericalCodes.Kernel.Tensor

/-!
# Mean square of an ordered sample matrix

The Frobenius norm is unchanged by sorting both axes. Only pairs of
distinct coordinates remain, so the original representative can be
changed on any null set, including the whole diagonal.
-/

noncomputable section
namespace SC.Sampling.Ordered
open Kernel MeasureTheory Filter
open scoped RealInnerProductSpace

variable {n : ℕ} {b : Square} {v : ℝ → ℝ → ℝ}

lemma permute (v : ℝ → ℝ → ℝ) (x : Fin n → ℝ) :
    hs (lift (sample v (sorted x))) ^ 2 = ∑ i, ∑ j, (sample v x i j)^2 := by
  rw [hs_sq (lift_fin _).hs,hsSq_lift]
  let s := Tuple.sort x
  have he (i j : Fin n) : sample v (sorted x) i j = sample v x (s i) (s j) := by
    simp only [sample,Matrix.of_apply,Equiv.apply_eq_iff_eq]
    rfl
  simp_rw [he]
  refine Eq.trans ?_ (Equiv.sum_comp s (fun i => ∑ j, (sample v x i j)^2))
  exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp s (fun j => (sample v x (s i) j)^2)

private lemma entry (hv : ∀ᵐ z ∂μ.prod μ, v z.1 z.2 = b z) (i j : Fin n) :
    Integrable (fun x => (sample v x i j)^2) (law n) ∧
    (∫ x, (sample v x i j)^2 ∂law n) =
      if i = j then 0 else ‖b‖^2 / n^2 := by
  by_cases h : i = j
  · simp [sample,h]
  let g (z : ℝ × ℝ) := (v z.1 z.2)^2
  have he : g =ᵐ[μ.prod μ] fun z => (b z)^2 :=
    hv.mono fun z hz => congrArg (· ^ 2) hz
  have hg : Integrable g (μ.prod μ) := (Lp.memLp b).integrable_sq.congr he.symm
  have hi : Integrable (fun x : Fin n → ℝ => g (x i,x j)) (law n) :=
    ((pair h).integrable_comp hg.aestronglyMeasurable).mpr hg
  have hi' : (∫ x : Fin n → ℝ, g (x i,x j) ∂law n) = ‖b‖^2 := by
    rw [integral_coord (pair h) hg,integral_congr_ae he,
      ← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [Real.inner_apply,sq]
  simp only [sample,Matrix.of_apply,if_neg h,div_pow]
  exact ⟨hi.div_const _,(integral_div _ (fun x : Fin n → ℝ => g (x i,x j))).trans
    (congrArg (· / (n:ℝ)^2) hi')⟩

theorem mean_square (hv : ∀ᵐ z ∂μ.prod μ, v z.1 z.2 = b z) (hn : 0 < n) :
    Integrable (fun x => hs (lift (sample v (sorted x))) ^ 2) (law n) ∧
    (∫ x, hs (lift (sample v (sorted x))) ^ 2 ∂law n) =
      (1 - 1/(n:ℝ)) * ‖b‖^2 := by
  simp_rw [permute]
  have hi (i : Fin n) : Integrable (fun x => ∑ j, (sample v x i j)^2) (law n) :=
    integrable_finsetSum _ fun j _ => (entry hv i j).1
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  have row (i : Fin n) : (∫ x, ∑ j, (sample v x i j)^2 ∂law n) =
      n * (‖b‖^2 / n^2) - ‖b‖^2 / n^2 := by
    rw [integral_finsetSum _ (fun j _ => (entry hv i j).1)]
    have he (j : Fin n) : (∫ x, (sample v x i j)^2 ∂law n) =
        ‖b‖^2 / n^2 - (if i = j then ‖b‖^2 / n^2 else 0) := by
      rw [(entry hv i j).2]
      split <;> simp
    simp [he,Finset.sum_sub_distrib]
  simp only [row,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  field_simp

theorem tail (hv : ∀ᵐ z ∂μ.prod μ, v z.1 z.2 = b z) (hn : 0 < n)
    {δ : ℝ} (hd : 0 < δ) :
    (law n).real {x | δ ≤ hs (lift (sample v (sorted x)))} ≤ ‖b‖^2 / δ^2 := by
  obtain ⟨hi,he⟩ := mean_square hv hn
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => sq_nonneg _) hi (δ^2)
  rw [he] at hm
  rw [le_div_iff₀ (sq_pos_of_pos hd),mul_comm]
  have hle : {x : Fin n → ℝ | δ ≤ hs (lift (sample v (sorted x)))} ⊆
      {x | δ^2 ≤ hs (lift (sample v (sorted x)))^2} :=
    fun _ hx => pow_le_pow_left₀ hd.le hx 2
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hle) (sq_nonneg _)).trans
    (hm.trans (mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ (by positivity))))

end SC.Sampling.Ordered
