import SphericalCodes.Recovery.Tail
import SphericalCodes.Kernel.Hilbert

/-!
# Selection by the row errors

Bound the mass of the discarded cells by summing the squared row
errors. The Hilbert–Schmidt estimates also bound the operator norm,
so the selected space has all the properties needed for correction.
-/

noncomputable section
open scoped RealInnerProductSpace Classical
open Finset SC.Kernel SC.Fixed
namespace SC.Recovery

variable {h m : ℕ} {M τ : ℝ} {D A K Q R B : Op} {s : Finset (Fin m)}

lemma residual_hs (hb : HS B) (m : ℕ) : HS (residual m B) :=
  ((hb.mul_left _).mul_right _).sub hb

lemma RowBound.small (hb : RowBound B M m) (hm : 0 < m) (ht : Tiny s M τ) (hτ : 0 ≤ τ)
    (hτ' : τ ≤ 1/4) (hf : HS B) (hc : hs (residual m B) ≤ 1/4) :
    Small B (space s) := by
  intro z hz
  have hr := ((residual m B).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right ((norm_le_hs (residual_hs hf m)).trans hc) (norm_nonneg _))
  have he : B z = (P m * B * P m) z - residual m B z := by
    rw [residual,sub_apply,sub_sub_cancel]
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  nlinarith [hb.op hm ht hτ z hz, norm_nonneg z]

lemma rows_le (hb : HS B) (m : ℕ) :
    (∑ i : Fin m, row B i ^ 2) ≤ m * hs (residual m B) ^ 2 := by
  have hr := residual_hs hb m
  rw [hs_sq hr]
  simp only [row,cell,map_smul,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_norm_star_le hr (e_orthonormal _)) (Nat.cast_nonneg _)

def selected (m : ℕ) (D A : Op) (τ : ℝ) : Finset (Fin m) :=
  univ.filter fun i => row D i ≤ τ ∧ row A i ≤ τ

lemma selected_tiny (hD : HS D) (hA : HS A) (hτ : 0 < τ)
    (herr : (hs (residual m D)^2 + hs (residual m A)^2) * M^2 ≤ τ^4) :
    Tiny (selected m D A τ) M τ := by
  let s := selected m D A τ
  have ht : (sᶜ.card:ℝ) * τ^2 ≤ m * (hs (residual m D)^2 + hs (residual m A)^2) := by
    rw [mul_add]
    refine le_trans ?_ (add_le_add (rows_le hD m) (rows_le hA m))
    rw [← sum_add_distrib]
    refine le_trans ?_ (sum_le_univ_sum_of_nonneg (s := sᶜ)
      (fun i => add_nonneg (sq_nonneg (row D i)) (sq_nonneg (row A i))))
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun i hi => ?_
    have hbad : ¬ (row D i ≤ τ ∧ row A i ≤ τ) := by simpa [s,selected] using hi
    rcases not_and_or.mp hbad with h | h <;>
      nlinarith [sq_nonneg (row D i), sq_nonneg (row A i)]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hτ)
  calc
    _ = ((sᶜ.card:ℝ) * τ^2) * M^2 := by unfold s; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ht (sq_nonneg _)
    _ = m * ((hs (residual m D)^2 + hs (residual m A)^2) * M^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg m)
    _ = _ := by ring

lemma selected_tests (h₀ : Schur h D A K R Q) (hD : RowBound D M m) (hA : RowBound A M m)
    (ht : Tiny (selected m D A τ) M τ) (hτ : 0 ≤ τ) :
    Tests (selected m D A τ) D A Q (4*τ) := by
  intro i a z hz
  rw [direction_image h₀,kept]
  split
  next hi =>
    obtain ⟨hd,ha⟩ := (mem_filter.mp hi).2
    have ho := ((space _).mem_orthogonal' _).mp hz _ (cell_mem _ hi)
    rw [inner_add_right,real_inner_smul_right,inner_sub_right,ho,zero_sub,
      ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
      real_inner_comm (cell i) (A z)]
    have hp := h₀.pos.isSymmetric.apply_clm z (cell i)
    rw [sub_apply,sub_apply,one_apply_eq_self,one_apply_eq_self,
      inner_sub_left,inner_sub_right] at hp
    have he : ⟪z,D (cell i)⟫ = ⟪cell i,D z⟫ := by
      rw [real_inner_comm (D z) (cell i)]
      linarith
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, show |sign a| = 1 by cases a <;> norm_num [sign],one_mul]
    linarith [hD.test ht hτ i hd z hz, hA.test ht hτ i ha z hz]
  next =>
    simp only [map_zero,sub_zero,smul_zero,add_zero,inner_zero_right,abs_zero]
    positivity

end SC.Recovery
