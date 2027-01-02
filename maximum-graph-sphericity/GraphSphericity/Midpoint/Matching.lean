import GraphSphericity.Odd.Defs

/-! # Recording all pairs and their contribution to the loss -/

noncomputable section
namespace GS.Midpoint
open GS.Odd

structure Matching {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (b : ℝ) (M m : ℕ) where
  e : ((Fin M ⊕ Fin M) ⊕ Fin m) ≃ Fin n
  close : ∀ i, b ≤ P (e (.inl (.inl i))) (e (.inl (.inr i)))
  max : ∀ i j, P (e (.inl (.inl i))) j ≤ P (e (.inl (.inl i))) (e (.inl (.inr i)))
  max' : ∀ i j, P (e (.inl (.inr i))) j ≤ P (e (.inl (.inl i))) (e (.inl (.inr i)))
  far : ∀ i j, P (e (.inr i)) j < b

namespace Matching
variable {n M m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {t p : ℝ}

def c (R : Matching P t M m) (i : Fin M) : ℝ :=
  P (R.e (.inl (.inl i))) (R.e (.inl (.inr i)))

def loss (R : Matching P t M m) (p : ℝ) := ∑ i, (C p / R.c i - 1)

theorem count (R : Matching P t M m) : 2*M+m = n := by
  simpa [two_mul] using Fintype.card_congr R.e

lemma c_pos (R : Matching P (b p) M m) (hp : 0 < p) (i : Fin M) : 0 < R.c i :=
  lt_of_lt_of_le (by unfold b; positivity) (R.close i)

lemma loss_nonneg (R : Matching P (b p) M m) (hp : 0 < p)
    (hC : ∀ i j, P i j ≤ C p) : 0 ≤ R.loss p := by
  refine Finset.sum_nonneg fun i _ => sub_nonneg.mpr ?_
  exact (one_le_div (R.c_pos hp i)).mpr (hC _ _)

end Matching
end GS.Midpoint
