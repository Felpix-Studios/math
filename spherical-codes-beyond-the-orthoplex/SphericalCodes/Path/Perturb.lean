import SphericalCodes.Path.Defs

/-!
# Effect of correcting the signed count

The bounds depend only on the total change in the column. In the
cubic estimate both columns vanish at zero, so the large diagonal
correlation never contributes.
-/

noncomputable section
namespace SC.Path
open Constructions

variable {m : ℕ} [NeZero m] {e f : ZMod m → ℝ} {C : ℝ}

lemma mass_fourier (b : ZMod m → ℝ) (hb : ∀ i, |b i| ≤ 1) (e f : ZMod m → ℝ) :
    |(∑ x, b x * e x) - ∑ x, b x * f x| ≤ mass (e-f) := by
  change |b ⬝ᵥ e - b ⬝ᵥ f| ≤ _
  rw [← dotProduct_sub,dotProduct_comm]
  simpa only [mul_one] using abs_dot_mass (e-f) b (fun i _ => hb i)

lemma mass_corr (he : signs e) (hf : signs f) (i : ZMod m) :
    |(e ⋆ᵣ e) i - (f ⋆ᵣ f) i| ≤ 2 * mass (e-f) := by
  rw [← Pi.sub_apply,cv_sq_sub]
  apply cv_abs_mass
  intro x
  rw [Pi.add_apply]
  exact (abs_add_le _ _).trans (by linarith only [he.le x,hf.le x])

lemma mass_cube (he : signs e) (hf : signs f) (hc : ∀ i, i ≠ 0 → |(f ⋆ᵣ f) i| ≤ C) :
    |cubic e - cubic f| ≤ 3 * mass (e-f) * (C + mass (e-f)) := by
  rw [cubic_diff he.1 hf.1]
  refine (abs_dot_mass _ _ (c := 3 * (C + mass (e-f))) ?_).trans_eq (by ring)
  intro i hi
  have hi' : i ≠ 0 := by rintro rfl; simp [he.2.1,hf.2.1] at hi
  have h : |(e ⋆ᵣ f) i - (f ⋆ᵣ f) i| ≤ mass (e-f) := by
    rw [cv_comm e f,← Pi.sub_apply,← cv_sub]
    simpa only [one_mul] using cv_abs_mass hf.le (e-f) i
  simp only [Pi.add_apply,abs_le]
  constructor <;> linarith only [abs_le.mp (mass_corr he hf i),abs_le.mp h,abs_le.mp (hc i hi')]

lemma cubic_neg (f : ZMod m → ℝ) : cubic (-f) = -cubic f := by
  rw [← neg_one_smul ℝ f,cubic,smul_cv,cv_smul,smul_dotProduct]
  simp [cubic]

end SC.Path
