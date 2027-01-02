import SphericalCodes.Sampling.Defs

/-! # Measurable kernels for the sampled powers -/

noncomputable section
namespace SC.Sampling
open MeasureTheory Kernel

variable {a d : ℝ → ℝ → ℝ} {A D : ℝ}

/-- A representative of the kernel of the product. -/
def compose (a d : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  ∫ w, a u w * d w v ∂μ

def powKer (a d : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => a
  | k+1 => compose (powKer a d k) d

def innerKer (a d : ℝ → ℝ → ℝ) (k : ℕ) (u v : ℝ) : ℝ :=
  ∫ w, powKer a d k u w * a v w ∂μ

lemma compose_measurable (ha : Measurable (Function.uncurry a))
    (hd : Measurable (Function.uncurry d)) : Measurable (Function.uncurry (compose a d)) := by
  have h : Measurable (fun z : (ℝ × ℝ) × ℝ => a z.1.1 z.2 * d z.2 z.1.2) :=
    (ha.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hd.comp (measurable_snd.prodMk measurable_fst.snd))
  exact h.stronglyMeasurable.integral_prod_right' (ν := μ) |>.measurable

lemma compose_bound (ha : ∀ u v, |a u v| ≤ A) (hd : ∀ u v, |d u v| ≤ D)
    (u v : ℝ) : |compose a d u v| ≤ A*D := by
  have hp := (abs_nonneg _).trans (ha u v)
  have h (w : ℝ) : ‖a u w * d w v‖ ≤ A*D := by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (ha u w) (hd w v) (abs_nonneg _) hp
  simpa [compose,Real.norm_eq_abs] using
    norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall h)

lemma powKer_measurable (ha : Measurable (Function.uncurry a))
    (hd : Measurable (Function.uncurry d)) (k : ℕ) :
    Measurable (Function.uncurry (powKer a d k)) := by
  induction k with
  | zero => exact ha
  | succ k ih => exact compose_measurable ih hd

lemma powKer_bound (ha : ∀ u v, |a u v| ≤ A) (hd : ∀ u v, |d u v| ≤ D)
    (k : ℕ) (u v : ℝ) : |powKer a d k u v| ≤ A * D^k := by
  induction k generalizing u v with
  | zero => simpa [powKer] using ha u v
  | succ k ih =>
    rw [pow_succ,← mul_assoc]
    exact compose_bound ih hd u v

lemma innerKer_bound (ha : ∀ u v, |a u v| ≤ A) (hd : ∀ u v, |d u v| ≤ D)
    (k : ℕ) (u v : ℝ) : |innerKer a d k u v| ≤ A * D^k * A :=
  compose_bound (powKer_bound ha hd k) (d := fun u v => a v u) (fun u v => ha v u) u v

end SC.Sampling
