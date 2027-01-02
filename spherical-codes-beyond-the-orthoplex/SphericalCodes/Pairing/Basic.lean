import PaperStatements
import SphericalCodes.Core.Minimum

/-!
# Pair and exception labels

A matching remembers the original labels, even if some of the input
vectors coincide. The pairs have scalar product at most −1 + δ. The
remaining labels have no such partner anywhere in the original code.
-/

noncomputable section
open EndStatement Finset
open scoped RealInnerProductSpace
namespace SC

variable {d n m b : ℕ} {s δ : ℝ} {x : Fin n → Space d}

lemma defect_le (x : Fin n → Space d) (i j : Fin n) :
    defect x i ≤ 1 + ⟪x i, x j⟫ := inf'_le _ (mem_univ j)

lemma defect_nonneg (h : Code x s) (i : Fin n) : 0 ≤ defect x i :=
  le_inf' _ _ fun j _ => by linarith [(abs_le.mp (code_abs h i j)).1]

namespace Pairing

variable (P : Pairing x δ m b)

include P in
theorem count : 2*m + b = n := by
  simpa [two_mul] using Fintype.card_congr P.e

theorem code (h : Code x s) : Code (Sum.elim (Sum.elim P.X P.Y) P.Z) s := by
  have he : Sum.elim (Sum.elim P.X P.Y) P.Z = x ∘ P.e := by
    funext i
    rcases i with (i | i) | i <;> rfl
  rw [he]
  exact code_comp h P.e.injective

theorem zcode (h : Code x s) : Code P.Z s :=
  code_comp h (P.e.injective.comp Sum.inr_injective)

theorem xy (i : Fin m) : 1 + ⟪P.X i, P.Y i⟫ ≤ δ := P.close i

theorem center (h : Code x s) (i : Fin m) :
    2 * ‖P.U i‖^2 = 1 + ⟪P.X i, P.Y i⟫ := by
  have hx : ⟪P.X i, P.X i⟫ = 1 := h.1 _
  have hy : ⟪P.Y i, P.Y i⟫ = 1 := h.1 _
  rw [← real_inner_self_eq_norm_sq, U, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_add_right, inner_add_right, hx, hy, real_inner_comm (P.X i)]
  ring

theorem account (h : Code x s) :
    ∑ i, defect x i = 4 * (∑ i, ‖P.U i‖^2) + ∑ j, defect x (P.e (.inr j)) := by
  rw [← Fintype.sum_equiv P.e (fun i => defect x (P.e i)) (defect x) (fun _ => rfl),
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  congr 1
  rw [← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun i _ => by rw [P.left_min, P.right_min]; linarith! [P.center h i]

theorem budget (h : Code x s) :
    4 * (∑ i, ‖P.U i‖^2) + b * δ ≤ ∑ i, defect x i := by
  rw [P.account h]
  gcongr
  simpa using (sum_le_sum (s := univ) fun j _ => (P.far j).le)

end Pairing

/-- Two partners at this cutoff coincide. The test vector is
`3 xᵢ / 2 + xⱼ + xₖ`, so no angle comparisons are needed. -/
lemma partner_unique (h : Code x s) (hs : s < 1/8) (hδ : δ ≤ 1/4)
    {i j k : Fin n} (hj : 1 + ⟪x i, x j⟫ ≤ δ) (hk : 1 + ⟪x i, x k⟫ ≤ δ) :
    j = k := by
  by_contra hne
  let u := (3/2:ℝ) • x i + x j + x k
  have hu : 0 ≤ ⟪u, u⟫ := real_inner_self_nonneg
  simp only [u, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, h.1] at hu
  rw [real_inner_comm (x i) (x j), real_inner_comm (x i) (x k),
    real_inner_comm (x j) (x k)] at hu
  linarith only [hu, h.2 j k hne, hj, hk, hs, hδ]

lemma partner_min (h : Code x s) (hs : s < 1/8) (hδ : δ ≤ 1/4)
    {i j : Fin n} (hj : 1 + ⟪x i, x j⟫ ≤ δ) :
    defect x i = 1 + ⟪x i, x j⟫ := by
  refine (defect_le _ _ _).antisymm (le_inf' _ _ fun k _ => ?_)
  rcases le_total (1 + ⟪x i, x k⟫) δ with hk | hk
  · rw [partner_unique h hs hδ hj hk]
  · exact hj.trans hk

end SC
