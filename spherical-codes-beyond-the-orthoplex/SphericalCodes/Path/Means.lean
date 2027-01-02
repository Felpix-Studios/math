import SphericalCodes.Path.Mask
import SphericalCodes.Path.Law

/-! # First moments of a walk with biased signs -/

noncomputable section
namespace SC.Path
open Constructions

variable {m : ℕ} [NeZero m] {a : ZMod m → ℝ} {M : ℝ}

omit [NeZero m] in
lemma admissible_prob (ha : ∀ x, |a x| ≤ M) (hp : M ≤ 1) :
    ∀ i, prob a i ∈ Set.Icc (0:ℝ) 1 := by
  intro i
  have h := abs_le.mp ((ha i).trans hp)
  unfold prob
  constructor <;> linarith

lemma column_factor (hs : sym a) (hz : a 0 = 0) (i : ZMod m)
    (f : (ZMod m → Bool) → ℝ) (hf : ∀ w, f (flip (rkey i) w) = f w) :
    avg (prob a) (fun w => column w i * f w) = a i * avg (prob a) f := by
  by_cases hi : i = 0
  · simp [hi,column,hz]
  have h : a (rkey i) = a i := by
    rcases (show i = rkey i ∨ i = -rkey i from Offsets.endpoints i) with h | h
    · exact congrArg a h.symm
    · exact (hs _).symm.trans (congrArg a h.symm)
  have he (w : ZMod m → Bool) :
      column w i * f w = 2 * (if w (rkey i) then f w else 0) - f w := by
    cases hw : w (rkey i) <;> simp [column,hi,hw] ; ring
  simp_rw [he]
  rw [avg_sub,avg_mul,avg_true _ _ f hf,prob,h]
  ring

lemma mask_factor (hs : sym a) (hz : a 0 = 0) (n : ℕ) (i : ZMod m)
    (f : (ZMod m → Bool) → ℝ) (hf : ∀ w, f (flip (rkey i) w) = f w) :
    avg (prob a) (fun w => (mask m n).val w i * f w) = raw a n i * avg (prob a) f := by
  change avg _ (fun w => raw (column w) n i * f w) = _
  by_cases h : Offsets.radius i ≤ n
  · simp only [raw,if_pos h,neg_mul]
    have he := avg_mul (prob a) (-1) (fun w => column w i * f w)
    simpa only [neg_one_mul,column_factor hs hz i f hf] using he
  · simp only [raw,if_neg h]
    exact column_factor hs hz i f hf

lemma mask_mean (hs : sym a) (hz : a 0 = 0) (n : ℕ) (i : ZMod m) :
    avg (prob a) (fun w => (mask m n).val w i) = raw a n i := by
  simpa using mask_factor hs hz n i (fun _ => 1) (fun _ => rfl)

lemma mask_mixed (hs : sym a) (hz : a 0 = 0) (n : ℕ) {i j : ZMod m}
    (hij : rkey i ≠ rkey j) :
    avg (prob a) (fun w => (mask m n).val w i * (mask m n).val w j) =
      raw a n i * raw a n j := by
  rw [mask_factor hs hz n i (fun w => (mask m n).val w j) _,mask_mean hs hz]
  intro w
  change (mask m n).val (turn (rkey i) w) j = _
  rw [(mask m n).flip,if_neg (show (mask m n).key j ≠ rkey i from hij.symm)]

omit [NeZero m] in
lemma raw_abs (a : ZMod m → ℝ) (n : ℕ) (i : ZMod m) : |raw a n i| = |a i| := by
  unfold raw
  split <;> simp

theorem corr_mean (hs : sym a) (hz : a 0 = 0) (ha : ∀ x, |a x| ≤ M) (hp : M ≤ 1)
    (hm : (m:ℝ) * M^2 ≤ Real.sqrt m) (n : ℕ) {i : ZMod m} (hi : i ≠ 0) :
    |avg (prob a) (fun w => ((mask m n).val w ⋆ᵣ (mask m n).val w) i)| ≤ 3 * Real.sqrt m := by
  let v := (mask m n).val
  simp only [cv_apply]
  rw [avg_sum (prob a) Finset.univ (fun x w => v w (i-x) * v w x)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x, (M^2 + if rkey (i-x) = rkey x then (1:ℝ) else 0) := by
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases h : rkey (i-x) = rkey x
      · rw [if_pos h]
        have hb (w : ZMod m → Bool) : |v w (i-x) * v w x| ≤ 1 := by
          rw [abs_mul]
          exact mul_le_one₀ ((mask m n).small w _) (abs_nonneg _) ((mask m n).small w _)
        refine le_trans ?_ (le_add_of_nonneg_left (sq_nonneg M))
        apply abs_le.mpr
        have hq := admissible_prob ha hp
        constructor
        · exact (avg_const (prob a) (-1)).symm.le.trans (avg_mono hq fun w => (abs_le.mp (hb w)).1)
        · exact (avg_mono hq fun w => (abs_le.mp (hb w)).2).trans_eq (avg_const _ _)
      · rw [if_neg h,add_zero,mask_mixed hs hz n h,abs_mul,raw_abs,raw_abs,sq]
        exact mul_le_mul (ha _) (ha _) (abs_nonneg _) ((abs_nonneg _).trans (ha 0))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter]
      simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,ZMod.card,mul_one]
      have hh : ((Finset.univ.filter fun x => rkey (i-x) = rkey x).card:ℝ) ≤ 2 :=
        by exact_mod_cast rkey_collision hi
      have h₁ : 1 ≤ Real.sqrt m := Real.one_le_sqrt.mpr (by exact_mod_cast NeZero.pos m)
      linarith

end SC.Path
