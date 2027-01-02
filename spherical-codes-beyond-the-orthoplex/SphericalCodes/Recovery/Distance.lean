import SphericalCodes.Recovery.Entries
import SphericalCodes.Recovery.Select
import SphericalCodes.Kernel.Trace

/-!
# Hilbert–Schmidt error of the table

In the grid basis each omitted row or column costs at most the
square of the kernel bound times the omitted mass. On the rest the
pointwise error is controlled by the correction estimate.
-/

noncomputable section
open scoped RealInnerProductSpace Classical
open Finset SC.Kernel
namespace SC.Recovery

variable {m : ℕ} {M τ : ℝ} {B : Op} {s : Finset (Fin m)} {X : Fin m → Fin m → ℝ}

private def loss (s : Finset (Fin m)) (M : ℝ) (i : Fin m) :=
  if i ∈ sᶜ then M^2 else 0

private lemma loss_sum (ht : Tiny s M τ) : (∑ i, loss s M i) ≤ m * τ^2 := by
  unfold loss
  rw [Fintype.sum_ite_mem, sum_const, nsmul_eq_mul]
  exact ht

private lemma omission (hb : RowBound B M m) (s : Finset (Fin m)) (i j : Fin m) :
    (⟪kept s i,B (kept s j)⟫ - ⟪cell i,B (cell j)⟫)^2 ≤ loss s M i + loss s M j := by
  have hs := sq_le_sq.mpr ((hb i j).trans (le_abs_self _))
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
    simp [kept,loss,hi,hj] <;> linarith [sq_nonneg M]

private lemma sum_error (hx : Close s B X (4*τ)) (hb : RowBound B M m)
    (ht : Tiny s M τ) (hp : 0 ≤ τ) (hu : τ ≤ 1/32) :
    (∑ i, ∑ j, (X i j - ⟪cell i,B (cell j)⟫)^2) ≤ (3*τ)^2 * (m:ℝ)^2 := by
  have he (i j : Fin m) :
      (X i j - ⟪cell i,B (cell j)⟫)^2 ≤
        2*τ^2 + (2 * loss s M i + 2 * loss s M j) := by
    have ha := (hx i j).trans (by nlinarith : 2*(4*τ)^2 ≤ τ)
    have h₁ := sq_le_sq.mpr (ha.trans (le_abs_self _))
    have h₂ := omission hb s i j
    nlinarith [sq_nonneg (X i j - 2 * ⟪kept s i,B (kept s j)⟫ + ⟪cell i,B (cell j)⟫)]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => he i j).trans ?_
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left (loss_sum ht) (Nat.cast_nonneg m),
    mul_nonneg (sq_nonneg τ) (sq_nonneg (m:ℝ))]

def matrix (X : Fin m → Fin m → ℝ) : Mat m := Matrix.of fun i j => X i j / m

private lemma hs_grid (hm : 0 < m) (hx : Close s B X (4*τ)) (hb : RowBound B M m)
    (ht : Tiny s M τ) (hp : 0 ≤ τ) (hu : τ ≤ 1/32) :
    hs (lift (matrix X - compress m B)) ≤ 3*τ := by
  have hmp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have he (i j : Fin m) :
      (matrix X - compress m B) i j = (X i j - ⟪cell i,B (cell j)⟫) / m := by
    rw [cell_entry,sub_div,mul_div_cancel_left₀ _ hmp.ne']
    rfl
  rw [hs,Real.sqrt_le_iff,hsSq_lift]
  refine ⟨by positivity,?_⟩
  simp_rw [he,div_pow,← sum_div]
  exact (div_le_iff₀ (by positivity)).mpr (sum_error hx hb ht hp hu)

theorem Close.distance (hx : Close s B X (4*τ)) (hm : 0 < m) (hb : RowBound B M m)
    (ht : Tiny s M τ) (hp : 0 ≤ τ) (hu : τ ≤ 1/32) (hf : HS B)
    (hc : hs (residual m B) ≤ τ) :
    hs (lift (matrix X) - B) ≤ 4*τ := by
  have he : lift (matrix X) - B =
      lift (matrix X - compress m B) + residual m B := by
    rw [lift_sub,lift_compress,residual]
    abel
  rw [he]
  refine (hs_add_le (lift_fin _).hs (residual_hs hf _)).trans ?_
  linarith [hs_grid hm hx hb ht hp hu]

end SC.Recovery
