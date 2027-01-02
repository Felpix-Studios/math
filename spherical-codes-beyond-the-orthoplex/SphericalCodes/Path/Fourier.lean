import SphericalCodes.Constructions.Scale

/-!
# Fourier bound for symmetric circulants

The unnormalized Fourier transform turns convolution into multiplication.
For a real symmetric column only the real character weights contribute.
-/

noncomputable section
namespace SC.Path
open Constructions ZMod
open scoped ComplexConjugate

variable {m : ℕ} [NeZero m]

def weight (i x : ZMod m) : ℝ := (stdAddChar (-(x*i))).re

lemma weight_small (i x : ZMod m) : |weight i x| ≤ 1 := by
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [stdAddChar_apply,Circle.norm_coe])

def coeff (u : ZMod m → ℝ) : ZMod m → ℂ := dft (fun x => (u x : ℂ))

lemma coeff_cv (u v : ZMod m → ℝ) (i : ZMod m) :
    coeff (u ⋆ᵣ v) i = coeff u i * coeff v i := by
  simp only [coeff,dft_apply,smul_eq_mul,cv_apply,Complex.ofReal_sum,
    Complex.ofReal_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun x => ?_
  have h : stdAddChar (-(x*i)) =
      stdAddChar (-((x-y)*i)) * stdAddChar (-(y*i)) := by
    rw [← AddChar.map_add_eq_mul,show -((x-y)*i) + -(y*i) = -(x*i) by ring]
  rw [Equiv.subRight_apply,h]
  ring

lemma coeff_reflect (u : ZMod m → ℝ) (i : ZMod m) :
    coeff (fun x => u (-x)) i = conj (coeff u i) := by
  change dft (fun x => (u (-x) : ℂ)) i = _
  rw [dft_comp_neg (fun x => (u x : ℂ)),coeff]
  simp only [dft_apply,smul_eq_mul,map_sum,map_mul,Complex.conj_ofReal,mul_neg,neg_neg]
  apply Finset.sum_congr rfl
  intro x _
  rw [stdAddChar_apply,stdAddChar_apply,AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj,
    starRingEnd_self_apply]

lemma coeff_even {e : ZMod m → ℝ} (hs : sym e) (i : ZMod m) :
    coeff e i = ↑(∑ x, weight i x * e x) := by
  have he : conj (coeff e i) = coeff e i := by
    rw [← coeff_reflect,funext hs]
  rw [← Complex.conj_eq_iff_re.mp he]
  simp [coeff,dft_apply,Complex.re_sum,weight]

lemma coeff_energy (u : ZMod m → ℝ) :
    (∑ i, ‖coeff u i‖ ^ 2) = m * len u ^ 2 := by
  let v := fun x => u (-x)
  have hzero : (v ⋆ᵣ u) 0 = len u ^ 2 := by
    rw [len_sq]
    simp [cv_apply,v,sq]
  have h : (∑ i, coeff (v ⋆ᵣ u) i) = (m:ℂ) * (len u ^ 2:ℝ) := by
    rw [← dft_apply_zero,coeff,dft_dft]
    simp only [neg_zero,hzero,smul_eq_mul]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast]
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_cv,coeff_reflect,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]

/-- Bounding the real Fourier coefficients controls the Euclidean
operator norm on arbitrary real columns. -/
theorem fourier_bound {e : ZMod m → ℝ} {C : ℝ} (hs : sym e) (hC : 0 ≤ C)
    (h : ∀ i, |∑ x, weight i x * e x| ≤ C) (u : ZMod m → ℝ) :
    len (e ⋆ᵣ u) ≤ C * len u := by
  apply le_of_sq_le_sq _ (mul_nonneg hC (len_nn u))
  apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ) by exact_mod_cast NeZero.pos m)
  rw [mul_pow,mul_left_comm (m:ℝ),← coeff_energy,← coeff_energy,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [coeff_cv,norm_mul,mul_pow,coeff_even hs,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (h i) 2) (sq_nonneg _)

end SC.Path
