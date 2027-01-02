import Mathlib

/-! # Independent biased coins on a finite set -/

noncomputable section
namespace SC.Path
open Finset Function

abbrev Coins (ι : Type) := ι → Bool

variable {ι : Type}

def flip [DecidableEq ι] (i : ι) (w : Coins ι) : Coins ι :=
  fun j => if j = i then !(w j) else w j

@[simp] theorem flip_self [DecidableEq ι] (i : ι) (w : Coins ι) :
    flip i w i = !(w i) := by simp [flip]

theorem flip_of_ne [DecidableEq ι] {i j : ι} (h : j ≠ i) (w : Coins ι) :
    flip i w j = w j := if_neg h

@[simp] theorem flip_flip [DecidableEq ι] (i : ι) (w : Coins ι) :
    flip i (flip i w) = w := by
  funext j
  by_cases hj : j = i <;> simp [flip, hj]

variable [Fintype ι]

def probability (p : ι → ℝ) (w : Coins ι) : ℝ :=
  ∏ i, if w i then p i else 1 - p i

def avg (p : ι → ℝ) (f : Coins ι → ℝ) : ℝ := by
  classical
  exact ∑ w, probability p w * f w

theorem avg_eq_sum [DecidableEq ι] (p : ι → ℝ) (f : Coins ι → ℝ) :
    avg p f = ∑ w, probability p w * f w := by
  unfold avg
  congr 2
  exact Subsingleton.elim ..

theorem probability_nonneg {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (w : Coins ι) :
    0 ≤ probability p w :=
  prod_nonneg fun i _ => by split; exact (hp i).1; exact sub_nonneg.mpr (hp i).2

theorem probability_sum [DecidableEq ι] (p : ι → ℝ) : ∑ w, probability p w = 1 := by
  unfold probability
  rw [← Fintype.prod_sum (fun i (b : Bool) => if b then p i else 1 - p i)]
  simp

@[simp] theorem avg_const (p : ι → ℝ) (c : ℝ) : avg p (fun _ => c) = c := by
  classical
  rw [avg_eq_sum, ← sum_mul, probability_sum, one_mul]

theorem avg_add (p : ι → ℝ) (f g : Coins ι → ℝ) :
    avg p (fun w => f w + g w) = avg p f + avg p g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_sub (p : ι → ℝ) (f g : Coins ι → ℝ) :
    avg p (fun w => f w - g w) = avg p f - avg p g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem avg_mul (p : ι → ℝ) (c : ℝ) (f : Coins ι → ℝ) :
    avg p (fun w => c * f w) = c * avg p f := by
  simp only [avg, mul_sum, mul_left_comm c]

theorem avg_mul_right (p : ι → ℝ) (f : Coins ι → ℝ) (c : ℝ) :
    avg p (fun w => f w * c) = avg p f * c := by
  simp only [avg, sum_mul, mul_assoc]

theorem avg_sum (p : ι → ℝ) {α : Type} (s : Finset α) (f : α → Coins ι → ℝ) :
    avg p (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, avg p (f i) := by
  simp only [avg, mul_sum]
  exact sum_comm

theorem avg_mono {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    {f g : Coins ι → ℝ} (h : ∀ w, f w ≤ g w) : avg p f ≤ avg p g :=
  sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (probability_nonneg hp w)

variable [DecidableEq ι]

omit [Fintype ι] in
theorem update_coin (i : ι) (w : Coins ι) (b : Bool) :
    update w i b = if b = w i then w else flip i w := by
  by_cases hb : b = w i
  · simp [hb]
  rw [if_neg hb]
  ext j
  by_cases hj : j = i
  · subst j
    simp only [update_self, flip_self]
    cases b <;> cases h : w i <;> simp_all
  simp [hj, flip]

/-- Integrate a single coin while holding all other coordinates fixed. -/
def resample (p : ι → ℝ) (i : ι) (f : Coins ι → ℝ) (w : Coins ι) : ℝ :=
  (1 - p i) * f (update w i false) + p i * f (update w i true)

omit [Fintype ι] in
theorem resample_flip (p : ι → ℝ) (i : ι) (f : Coins ι → ℝ) (w : Coins ι) :
    resample p i f (flip i w) = resample p i f w := by
  cases h : w i <;> simp [resample, update_coin, h]

theorem avg_resample (p : ι → ℝ) (i : ι) (f : Coins ι → ℝ) :
    avg p (resample p i f) = avg p f := by
  let a (w : Coins ι) := probability p w * resample p i f w - probability p w * f w
  have ha (w : Coins ι) : a w = -a (flip i w) := by
    have hrest : (∏ j ∈ univ.erase i, if flip i w j then p j else 1 - p j) =
        ∏ j ∈ univ.erase i, if w j then p j else 1 - p j :=
      prod_congr rfl fun j hj => by rw [flip_of_ne (mem_erase.mp hj).1]
    dsimp only [a, probability]
    rw [← mul_prod_erase univ _ (mem_univ i),
      ← mul_prod_erase univ (fun j => if flip i w j then p j else 1 - p j) (mem_univ i),
      hrest, resample_flip]
    cases h : w i <;> simp [resample, update_coin, h] <;> ring
  have hf : Involutive (flip i) := flip_flip i
  have hs := Fintype.sum_bijective (flip i) hf.bijective a (fun w => -a w) ha
  rw [sum_neg_distrib] at hs
  have hz : (∑ w, a w) = 0 := by linarith
  simpa only [a, sum_sub_distrib, sub_eq_zero, avg_eq_sum] using hz

theorem avg_true (p : ι → ℝ) (i : ι) (f : Coins ι → ℝ)
    (hf : ∀ w, f (flip i w) = f w) :
    avg p (fun w => if w i then f w else 0) = p i * avg p f := by
  rw [← avg_resample p i, ← avg_mul]
  congr 1
  funext w
  simp only [resample, update_self]
  cases h : w i <;> simp [update_coin, h, hf]

end SC.Path
