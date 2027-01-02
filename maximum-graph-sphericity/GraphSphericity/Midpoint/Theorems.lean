import GraphSphericity.Midpoint.Extract
import GraphSphericity.Midpoint.Square

/-! # The midpoint inequality for the loss of a threshold matching -/

noncomputable section
namespace GS.Midpoint
open EndStatement GS.Odd Finset
open scoped RealInnerProductSpace

variable {M : ℕ} {c : Fin M → ℝ} {p γ B : ℝ}

/-- Use the same vector with entries qᵢ√cᵢ in both Cauchy–Schwarz bounds. -/
private lemma weighted (hc : ∀ i, 0 < c i) (q f : Fin M → ℝ) :
    ∑ i, q i * f i ≤ √(∑ i, c i * q i^2) * √(∑ i, f i^2/c i) := by
  have hh (i) : q i * √(c i) * (f i / √(c i)) = q i * f i := by
    rw [mul_assoc,mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hc i)).ne']
  have ha (i) : (q i * √(c i))^2 = c i * q i^2 := by
    rw [mul_pow,Real.sq_sqrt (hc i).le,mul_comm]
  have hb (i) : (f i / √(c i))^2 = f i^2/c i := by
    rw [div_pow,Real.sq_sqrt (hc i).le]
  rw [← Real.sqrt_mul (sum_nonneg (fun i _ => mul_nonneg (hc i).le (sq_nonneg _)))]
  apply Real.le_sqrt_of_sq_le
  simpa only [hh,ha,hb] using sum_mul_sq_le_sq_mul_sq univ
    (fun i => q i * √(c i)) (fun i => f i / √(c i))

private theorem cancel (hp : 0 < p) (hg : 0 ≤ γ)
    (hc : ∀ i, 0 < c i) (hcap : ∀ i, c i ≤ C p)
    (hB : B = ∑ i, (C p / c i - 1)) (q : Fin M → ℝ) (hq : ∑ i, q i = 1)
    (h : √(∑ i, c i * q i^2) ≤ √(p*(1+2*γ)) + √γ * ∑ i, q i * √(C p - c i)) :
    1 ≤ √(p*(1+2*γ)*(M+B)/C p) + √(γ*B) := by
  let T := √(∑ i, c i * q i^2)
  have hC : 0 < C p := by unfold C; positivity
  have h₁ : 1 ≤ T * √((M+B)/C p) := by
    have hu : (∑ i, 1/c i) = (M+B)/C p := by
      rw [eq_div_iff hC.ne',hB,sum_sub_distrib,sum_mul]
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
        div_mul_eq_mul_div,one_mul]
      ring
    simpa only [mul_one,one_pow,hq,hu] using weighted hc q (fun _ => 1)
  have h₂ : ∑ i, q i * √(C p - c i) ≤ T * √B := by
    have hv (i) : √(C p - c i)^2 / c i = C p / c i - 1 := by
      rw [Real.sq_sqrt (sub_nonneg.mpr (hcap i)),sub_div,div_self (hc i).ne']
    simpa only [hv,hB] using weighted hc q (fun i => √(C p - c i))
  have hT : 0 < T := by
    refine lt_of_le_of_ne (Real.sqrt_nonneg _) fun ht => ?_
    rw [← ht,zero_mul] at h₁
    exact one_pos.not_ge h₁
  apply le_of_mul_le_mul_left _ hT
  rw [mul_one]
  calc
    T ≤ _ := h
    _ ≤ √(p*(1+2*γ)) * (T * √((M+B)/C p)) + √γ * (T * √B) :=
      add_le_add (le_mul_of_one_le_right (Real.sqrt_nonneg _) h₁)
        (mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg _))
    _ = _ := by
      rw [mul_div_assoc,Real.sqrt_mul (by positivity : 0 ≤ p*(1+2*γ)),Real.sqrt_mul hg]
      ring

theorem midpoint {d M m k : ℕ} {x : Fin (2*d+1) → Space d} {p s : ℝ}
    (hx : Code x s) (hs : 0 < s) (hs' : s < 1) (he : s/(1-s) = p)
    (hp : 0 < p) (R : Matching (shift s x) (b p) M m)
    (hk : 2*k=m+1) (hm : (m:ℝ)*p < 1) :
    1 ≤ √(p*(1+2*(p*k/(1-m*p)))*(M+R.loss p)/C p) +
      √(p*k/(1-m*p)*R.loss p) := by
  obtain ⟨w⟩ := orient hx hs hs' he R hk hm
  have hg := div_nonneg (mul_nonneg hp.le (Nat.cast_nonneg k)) (sub_nonneg.mpr hm.le)
  have hγ : 2*(p*k/(1-m*p))*((1-s)*(1-m*p)/2) = s*k := by
    calc
      _ = p*k/(1-m*p)*(1-m*p)*(1-s) := by ring
      _ = p*(1-s)*k := by rw [div_mul_cancel₀ _ (sub_pos.mpr hm).ne']; ring
      _ = _ := by rw [← (div_eq_iff (sub_pos.mpr hs').ne').mp he]
  exact cancel hp hg (R.c_pos hp) (w.cap hs' he) rfl w.q w.total (w.scaled hs hs' he hg hγ)

end GS.Midpoint
