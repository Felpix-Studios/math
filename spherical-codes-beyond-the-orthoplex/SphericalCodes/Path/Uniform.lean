import SphericalCodes.Path.Bias
import SphericalCodes.Path.Cubic
import SphericalCodes.Path.Select
import SphericalCodes.Path.Transfer

/-!
# A single realization for the whole walk

At each prefix we test the signed count, the m real Fourier coefficients
and the m correlations. The cubic only needs a variance bound at the
initial state, since the other endpoint is its negative.
-/

noncomputable section
namespace SC.Path
open Constructions Filter

variable {m : ℕ} [NeZero m]

private abbrev Test (m : ℕ) := Fin (m+1) × (Option (ZMod m) ⊕ ZMod m)

private def test (u : Test m) (w : ZMod m → Bool) : ℝ :=
  let v := (mask m u.1).val w
  match u.2 with
  | .inl none => ∑ x, v x
  | .inl (some i) => ∑ x, weight i x * v x
  | .inr i => (v ⋆ᵣ v) i

private lemma test_card (m : ℕ) [NeZero m] : Fintype.card (Test m) ≤ 10*m^2 := by
  simp only [Test,Fintype.card_prod,Fintype.card_fin,Fintype.card_sum,Fintype.card_option,ZMod.card]
  nlinarith [NeZero.pos m]

private lemma test_change (u : Test m) (i : ZMod m) (w : ZMod m → Bool) :
    |test u (flip i w) - test u w| ≤ 16 := by
  rcases u with ⟨n,(_|j)⟩
  · rename_i a
    have h := (mask m n).turn_mass w i
    cases a with
    | none =>
      simp only [test,← Finset.sum_sub_distrib]
      exact (abs_total ((mask m n).val (turn i w) - (mask m n).val w)).trans (h.trans (by norm_num))
    | some j =>
      exact (mass_fourier _ (weight_small j) _ _).trans (h.trans (by norm_num))
  · exact (mask m n).turn_corr w i j

private lemma mean_count {a : ZMod m → ℝ} (hs : sym a) (hz : a 0 = 0) (n : Fin (m+1)) :
    avg (prob a) (test (n,.inl none)) = ∑ x, raw a n x := by
  change avg (prob a) (fun w => ∑ x, (mask m n).val w x) = _
  rw [avg_sum (prob a) Finset.univ (fun x w => (mask m n).val w x)]
  simp only [mask_mean hs hz]

private lemma mean_fourier {a : ZMod m → ℝ} {M : ℝ} (hs : sym a) (hz : a 0 = 0)
    (ha : ∀ x, |a x| ≤ M) (n : Fin (m+1)) (i : ZMod m) :
    |avg (prob a) (test (n,.inl (some i)))| ≤ (m:ℝ)*M := by
  change |avg (prob a) (fun w => ∑ x, weight i x * (mask m n).val w x)| ≤ _
  rw [avg_sum (prob a) Finset.univ (fun x w => weight i x * (mask m n).val w x)]
  simp only [avg_mul,mask_mean hs hz]
  conv_rhs => rw [← ZMod.card m,← Finset.card_univ]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_bound fun x _ => ?_)
  rw [abs_mul,raw_abs]
  exact (mul_le_of_le_one_left (abs_nonneg _) (weight_small _ _)).trans (ha x)

/-- Simultaneous bounds before correcting the signed count. -/
theorem uniform :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero m],
    1 ≤ Real.log m → Real.sqrt m * Real.sqrt (Real.log m) ≤ (m:ℝ)^((7:ℝ)/10) →
    ∃ e : ZMod m → ℝ, signs e ∧
      (∀ n ≤ m, |∑ x, raw e n x| ≤ 200 * (Real.sqrt m * Real.sqrt (Real.log m))) ∧
      (∀ n ≤ m, ∀ i, |∑ x, weight i x * raw e n x| ≤ 200*(m:ℝ)^((7:ℝ)/10)) ∧
      (∀ n ≤ m, ∀ i, i ≠ 0 →
        |(raw e n ⋆ᵣ raw e n) i| ≤ 200 * (Real.sqrt m * Real.sqrt (Real.log m))) ∧
      |cubic e - (m:ℝ)^((11:ℝ)/10)/4| ≤ 2*10^6 * (m:ℝ) := by
  filter_upwards [choose_bias,select] with m h₁ h₂
  intro inst hlog hfl
  obtain ⟨a,M,hs,hz,ha,hp,hm,hf,hc,hg⟩ := h₁
  obtain ⟨w,hw,hw'⟩ := h₂ (prob a) test (fun w => cubic (column w))
    (admissible_prob ha hp) (test_card m) test_change (cubic_variance hs hz ha hp hm)
  have h₃ := Real.one_le_sqrt.mpr hlog
  have h₄ : 1 ≤ Real.sqrt m := Real.one_le_sqrt.mpr (by exact_mod_cast NeZero.pos m)
  have h₅ := le_mul_of_one_le_right (Real.sqrt_nonneg m) h₃
  refine ⟨column w,column_signs w,?_,?_,?_,?_⟩
  · intro n hn
    have h := hw (⟨n,by omega⟩,.inl none)
    rw [mean_count hs hz] at h
    change |(∑ x, raw (column w) n x) - (∑ x, raw a n x)| ≤ _ at h
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h,abs_le.mp (hc n),h₄,h₅]
  · intro n hn i
    let t : Fin (m+1) := ⟨n,by omega⟩
    have h := hw (t,.inl (some i))
    have hd := (mean_fourier hs hz ha t i).trans hf
    change |test (t,.inl (some i)) w| ≤ _
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h,abs_le.mp hd,hfl]
  · intro n hn i hi
    let t : Fin (m+1) := ⟨n,by omega⟩
    have h := hw (t,.inr i)
    have hd : |avg (prob a) (test (t,.inr i))| ≤ 3*Real.sqrt m :=
      corr_mean hs hz ha hp hm n hi
    change |test (t,.inr i) w| ≤ _
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h,abs_le.mp hd,h₄,h₅]
  · rw [← hg,abs_le]
    constructor <;> linarith only [abs_le.mp hw',abs_le.mp (cubic_mean hs hz ha hp hm),
      Nat.cast_nonneg (α := ℝ) m]

end SC.Path
