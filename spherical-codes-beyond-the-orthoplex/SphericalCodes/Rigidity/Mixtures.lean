import EndStatement
import SphericalCodes.Rigidity.Plane

/-!
# Nonnegative mixtures for the circle lemma

The positive and negative parts of a representation use disjoint sets
of labels. Testing the two equal mixtures gives a lower bound on the
cross product of the two original mixtures.
-/
noncomputable section
namespace SC.Rigidity.Directions
open scoped InnerProductSpace
open Finset
variable {n b d : ℕ}

def mix (X : Fin n → V d) (q : Fin n → ℝ) := ∑ i, q i • X i
def total (q : Fin n → ℝ) := ∑ i, q i

lemma mix_expand (X : Fin n → V d) (Y : Fin b → V d)
    (q : Fin n → ℝ) (r : Fin b → ℝ) :
    ⟪mix X q,mix Y r⟫_ℝ = ∑ i, ∑ j, q i * r j * ⟪X i,Y j⟫_ℝ := by
  unfold mix
  rw [sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma mix_bound (X : Fin n → V d) (Y : Fin b → V d)
    (q : Fin n → ℝ) (r : Fin b → ℝ) (σ : ℝ)
    (h : ∀ i j, q i * r j * ⟪X i,Y j⟫_ℝ ≤ q i * r j * σ) :
    ⟪mix X q,mix Y r⟫_ℝ ≤ σ * total q * total r := by
  rw [mix_expand]
  refine (sum_le_sum (fun i _ => sum_le_sum (fun j _ => h i j))).trans_eq ?_
  simp only [← sum_mul, ← mul_sum, total]
  ring

lemma mix_same (X Y : Fin n → V d) (q : Fin n → ℝ) (σ : ℝ)
    (hq : ∀ i, 0 ≤ q i) (h : ∀ i j, i ≠ j → ⟪X i,Y j⟫_ℝ ≤ σ) (hσ : 0 < σ) :
    ⟪mix X q,mix Y q⟫_ℝ ≤ σ * total q ^ 2 + ∑ i, ⟪X i,Y i⟫_ℝ * q i ^ 2 := by
  have hu (i j : Fin n) : q i * q j * ⟪X i,Y j⟫_ℝ ≤
      q i * q j * σ + if i = j then ⟪X i,Y i⟫_ℝ * q i ^ 2 else 0 := by
    by_cases hij : i = j
    · subst j; rw [if_pos rfl]
      linarith only [mul_nonneg (sq_nonneg (q i)) hσ.le]
    · rw [if_neg hij, add_zero]
      exact mul_le_mul_of_nonneg_left (h i j hij) (mul_nonneg (hq i) (hq j))
  rw [mix_expand]
  refine (sum_le_sum (fun i _ => sum_le_sum (fun j _ => hu i j))).trans_eq ?_
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true, ← sum_mul, ← mul_sum, total]
  ring

lemma mix_add (Y : Fin b → V d) (p r : Fin b → ℝ) (g : Fin b → ℝ)
    (h : ∀ i, p i - r i = g i) : mix Y p - mix Y r = mix Y g := by
  simp only [mix, ← sum_sub_distrib, ← sub_smul, h]

lemma mix_lower (X X' : Fin n → V d) (Y : Fin b → V d)
    (q : Fin n → ℝ) (g : Fin b → ℝ) (σ : ℝ)
    (hq : ∀ i, 0 ≤ q i) (hσ : 0 < σ)
    (hXY : ∀ i j, ⟪X i,Y j⟫_ℝ ≤ σ) (hX'Y : ∀ i j, ⟪X' i,Y j⟫_ℝ ≤ σ)
    (hYY : ∀ i j, i ≠ j → ⟪Y i,Y j⟫_ℝ ≤ σ)
    (hg : mix Y g = mix X q - mix X' q) :
    -(σ * (total q * (∑ i, |g i|) + (∑ i, |g i|)^2 / 4)) ≤ ⟪mix X q,mix X' q⟫_ℝ := by
  let p := fun i => max (g i) 0
  let r := fun i => max (-(g i)) 0
  have hp (i : Fin b) : 0 ≤ p i := le_max_right _ _
  have hr (i : Fin b) : 0 ≤ r i := le_max_right _ _
  have hpr (i : Fin b) : p i - r i = g i ∧ p i + r i = |g i| ∧ r i * p i = 0 := by
    unfold p r
    rcases le_total 0 (g i) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
      simp
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]
      simp
  have ht : (∑ i, |g i|) = total p + total r := by
    rw [total,total,← sum_add_distrib]
    exact sum_congr rfl fun i _ => (hpr i).2.1.symm
  have he : mix X q + mix Y r = mix X' q + mix Y p := by
    have h := (mix_add Y p r g (fun i => (hpr i).1)).trans hg
    rw [add_comm (mix X' q)]
    exact sub_eq_sub_iff_add_eq_add.mp h.symm
  have hnn : 0 ≤ ⟪mix X q + mix Y r,mix X' q + mix Y p⟫_ℝ := by
    rw [he]
    exact real_inner_self_nonneg
  have h1 := mix_bound X Y q p σ (fun i j =>
    mul_le_mul_of_nonneg_left (hXY i j) (mul_nonneg (hq i) (hp j)))
  have h2 := mix_bound X' Y q r σ (fun i j =>
    mul_le_mul_of_nonneg_left (hX'Y i j) (mul_nonneg (hq i) (hr j)))
  have h3 : ⟪mix Y r,mix Y p⟫_ℝ ≤ σ * total r * total p := by
    apply mix_bound
    intro i j
    by_cases hij : i = j
    · subst j; rw [(hpr i).2.2, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hYY i j hij) (mul_nonneg (hr i) (hp j))
  rw [ht]
  simp only [inner_add_left, inner_add_right, real_inner_comm (mix X' q) (mix Y r)] at hnn
  linarith only [h1,h2,h3,hnn,mul_nonneg hσ.le (sq_nonneg (total p - total r))]

end SC.Rigidity.Directions
