import Mathlib

/-!
# Inverse positivity and a scaled row bound

For a positive definite real matrix with nonpositive off-diagonal
entries, test the equation against the negative part of the solution.
The second lemma uses the inequality 2ab ≤ a² + b² after diagonal scaling.
-/

noncomputable section
namespace GS.Midpoint.Scaling
open Matrix Finset
variable {ι : Type} [Fintype ι]

theorem solve {A : Matrix ι ι ℝ} {c : ℝ} (hc : 0 < c)
    (hA : ∀ u : ι → ℝ, c * (∑ i, (u i)^2) ≤ u ⬝ᵥ (A *ᵥ u))
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) :
    ∃ u : ι → ℝ, A *ᵥ u = b ∧ ∀ i, 0 ≤ u i := by
  have eq_zero (u : ι → ℝ) (h : u ⬝ᵥ (A *ᵥ u) ≤ 0) : u = 0 := by
    have hu := (hA u).trans h
    ext i
    have hi : (u i)^2 ≤ ∑ j, (u j)^2 :=
      single_le_sum (f := fun j => (u j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
    simp only [Pi.zero_apply]
    by_contra hn
    exact (mul_pos hc ((sq_pos_of_ne_zero hn).trans_le hi)).not_ge hu
  have hinj : Function.Injective A.mulVecLin := by
    intro u v he
    apply sub_eq_zero.mp
    apply eq_zero
    rw [← mulVecLin_apply, map_sub, he, sub_self, dotProduct_zero]
  obtain ⟨u,hu⟩ := LinearMap.surjective_of_injective hinj b
  change A *ᵥ u = b at hu
  refine ⟨u,hu,?_⟩
  let w : ι → ℝ := fun i => max (-u i) 0
  have hp (i : ι) : 0 ≤ w i := le_max_right _ _
  have hn (i : ι) : 0 ≤ (w + u) i := by
    simp only [Pi.add_apply, w]
    linarith [le_max_left (-u i) (0:ℝ)]
  have hwu : w ⬝ᵥ (A *ᵥ (w + u)) ≤ 0 := by
    simp only [dotProduct, mulVec, mul_sum]
    apply sum_nonpos
    intro i _
    apply sum_nonpos
    intro j _
    by_cases hij : i = j
    · subst j
      simp only [w, Pi.add_apply]
      rcases le_total 0 (u i) with hi | hi
      · simp [max_eq_right (neg_nonpos.mpr hi)]
      · simp [max_eq_left (neg_nonneg.mpr hi)]
    exact mul_nonpos_of_nonneg_of_nonpos (hp i)
      (mul_nonpos_of_nonpos_of_nonneg (hoff i j hij) (hn j))
  rw [mulVec_add, hu, dotProduct_add] at hwu
  have hwb : 0 ≤ w ⬝ᵥ b := sum_nonneg fun i _ => mul_nonneg (hp i) (hb i)
  have hw := eq_zero w (by linarith)
  intro i
  have hi : max (-u i) 0 = 0 := congrFun hw i
  linarith [le_max_left (-u i) (0:ℝ)]

theorem scaled {Q : ι → ι → ℝ} (hQ : ∀ i j, 0 ≤ Q i j) (hs : ∀ i j, Q i j = Q j i)
    (z : ι → ℝ) (hz : ∀ i, 0 < z i) {r : ℝ}
    (hrow : ∀ i, ∑ j, Q i j * z j ≤ r * z i) (u : ι → ℝ) :
    (∑ i, ∑ j, Q i j * u i * u j) ≤ r * ∑ i, (u i)^2 := by
  let f := fun i j => Q i j * z j * (u i ^ 2 / z i)
  have hf : ∑ i, ∑ j, f i j ≤ r * ∑ i, (u i)^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    simp only [f, ← sum_mul]
    calc
      _ ≤ r * z i * (u i ^ 2 / z i) := mul_le_mul_of_nonneg_right (hrow i) (div_nonneg (sq_nonneg _) (hz i).le)
      _ = _ := by field_simp [(hz i).ne']
  have ht : 2 * (∑ i, ∑ j, Q i j * u i * u j) ≤ ∑ i, ∑ j, (f i j + f j i) := by
    simp only [mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    simp only [f, hs j i]
    have hi := hz i
    have hj := hz j
    field_simp
    nlinarith only [mul_nonneg (hQ i j) (sq_nonneg (z i*u j-z j*u i))]
  simp_rw [sum_add_distrib] at ht
  rw [sum_comm (f := fun i j => f j i)] at ht
  linarith
end GS.Midpoint.Scaling
