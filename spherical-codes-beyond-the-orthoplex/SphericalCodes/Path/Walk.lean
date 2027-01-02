import SphericalCodes.Path.Uniform
import SphericalCodes.Path.Scales

/-!
# A balanced path with a prescribed cubic change

The scale of the endpoint error here is explicit. In particular
`error_small` shows that it is little-o of the leading term.
-/

noncomputable section
namespace SC.Path
open Constructions Filter

variable {m : ℕ} [NeZero m]

/-- The length and the column at every step of the path in Lemma A.1. -/
structure Walk (l : ℕ) (e : ℕ → ZMod m → ℝ) : Prop where
  sign : ∀ n ≤ l, signs (e n)
  count : ∀ n ≤ l, |∑ x, e n x| ≤ 2
  move : ∀ n < l, swap (e n) (e (n+1))
  operator : ∀ n ≤ l, ∀ v, len (e n ⋆ᵣ v) ≤ 20200 * (m:ℝ)^((7:ℝ)/10) * len v
  corr : ∀ n ≤ l, ∀ i, i ≠ 0 → |(e n ⋆ᵣ e n) i| ≤ 10^5 * Real.sqrt (Real.log m) * Real.sqrt m
  start : |cubic (e 0) + (m:ℝ)^((11:ℝ)/10)/4| ≤ error m
  finish : |cubic (e l) - (m:ℝ)^((11:ℝ)/10)/4| ≤ error m

lemma Walk.common {l : ℕ} {e : ℕ → ZMod m → ℝ} (h : Walk l e)
    (n : ℕ) (hn : n ≤ l) : ∑ x, e n x = ∑ x, e 0 x := by
  induction n with
  | zero => rfl
  | succ n ih => exact (h.move n hn).1.symm.trans (ih (by omega))

lemma trace_cube {e : ZMod m → ℝ} (hs : sym e) :
    Matrix.trace (Matrix.circulant e ^ 3) = (m:ℝ) * cubic e := by
  have h : (e ⋆ᵣ (e ⋆ᵣ e)) 0 = cubic e := by
    rw [cv_apply,cubic,dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [zero_sub,hs i]
  rw [pow_succ',sq,Matrix.circulant_mul,Matrix.circulant_mul]
  change Matrix.trace (Matrix.circulant (e ⋆ᵣ (e ⋆ᵣ e))) = _
  simp [Matrix.trace,Matrix.circulant_apply,h,ZMod.card]

omit [NeZero m] in
private lemma budget (hl : 1 ≤ Real.log m) :
    40000 * (200 * fluct m)^2 + 2*10^6*(m:ℝ) ≤ error m := by
  have hf : fluct m ^ 2 = (m:ℝ) * Real.log m := by
    rw [fluct,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (zero_le_one.trans hl)]
  rw [mul_pow,hf,error]
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg m),Nat.cast_nonneg (α := ℝ) m]

/-- Lemma A.1, with endpoint errors O(m log m). -/
theorem walk : ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], ∃ (l : ℕ) (e : ℕ → ZMod m → ℝ), Walk l e := by
  filter_upwards [scales,uniform] with m h hu
  intro inst
  obtain ⟨e,he,hc,hf,ha,hg⟩ := hu h.1 h.2.1
  have hp : 1 ≤ 200 * fluct m := by
    have hm : 1 ≤ Real.sqrt m := Real.one_le_sqrt.mpr (by exact_mod_cast NeZero.pos m)
    have hh : 1 ≤ fluct m := one_le_mul_of_one_le_of_one_le hm (Real.one_le_sqrt.mpr h.1)
    linarith
  obtain ⟨l,f,hs,ht,h₀,h₁⟩ := transfer he hp
    (mul_le_mul_of_nonneg_left h.2.1 (by norm_num : (0:ℝ) ≤ 200)) hc hf ha
  have hb := budget (m := m) h.1
  refine ⟨l,f,fun n hn => (hs n hn).1,fun n hn => (hs n hn).2.1,ht,?_,?_,?_,?_⟩
  · intro n hn v
    exact ((hs n hn).2.2.1 v).trans_eq (by ring)
  · intro n hn i hi
    refine ((hs n hn).2.2.2 i hi).trans ?_
    unfold fluct
    linarith only [mul_nonneg (Real.sqrt_nonneg m) (Real.sqrt_nonneg (Real.log m))]
  · rw [abs_le]
    constructor <;> linarith only [hb,abs_le.mp h₀,abs_le.mp hg]
  · rw [abs_le]
    constructor <;> linarith only [hb,abs_le.mp h₁,abs_le.mp hg]

end SC.Path
