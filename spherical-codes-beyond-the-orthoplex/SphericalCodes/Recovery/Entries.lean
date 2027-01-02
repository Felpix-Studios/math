import SphericalCodes.Recovery.Table

/-!
# Separating the four signs

Averaging the four signed errors, with signs for the mixed and
difference blocks, gives the same unconditional error bound on each
of the three blocks.
-/

noncomputable section
open scoped RealInnerProductSpace Classical
open SC.Kernel SC.Fixed
namespace SC.Recovery

variable {h m : ℕ} {b δ : ℝ} {D A K : Op} {s : Finset (Fin m)}
  {T : Table h b} {ι : Fin m ≃ T.I}

private lemma endpoint (i : T.I) (a : Bool) : T.x i a = T.U i + sign a • T.W i := by
  cases a <;> norm_num [Table.U,Table.W,sign] <;> module

private lemma pair (hx : Accurate s D A K δ T ι) (i j : Fin m) (a b : Bool) :
    ⟪T.x (ι i) a,T.x (ι j) b⟫ =
      T.K (ι i) (ι j) + sign a * T.A (ι j) (ι i) + sign b * T.A (ι i) (ι j)
        - sign a * sign b * T.D (ι i) (ι j)
        + if i = j then sign a * sign b * (m:ℝ) else 0 := by
  rw [endpoint,endpoint,inner_add_left,inner_add_right,inner_add_right,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
    real_inner_comm (T.U (ι j)) (T.W (ι i))]
  simp only [Table.K,Table.A,Table.D,hx.1,inv_inv,Equiv.apply_eq_iff_eq]
  split <;> ring

private lemma kernel_pair (f g : H) (a b : Bool) :
    ⟪f,signed D A K a b g⟫ =
      ⟪f,K g⟫ + sign a * ⟪g,A f⟫ + sign b * ⟪f,A g⟫ - sign a * sign b * ⟪f,D g⟫ := by
  simp only [signed,add_apply,sub_apply,smul_apply,inner_add_right,inner_sub_right,
    real_inner_smul_right,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,real_inner_comm g (A f)]

def Close (s : Finset (Fin m)) (B : Op) (X : Fin m → Fin m → ℝ) (δ : ℝ) : Prop :=
  ∀ i j : Fin m, |X i j - ⟪kept s i,B (kept s j)⟫| ≤ 2*δ^2

lemma Accurate.entries (hx : Accurate s D A K δ T ι) :
    Close s D (fun i j => T.D (ι i) (ι j)) δ ∧
    Close s A (fun i j => T.A (ι i) (ι j)) δ ∧
    Close s K (fun i j => T.K (ι i) (ι j)) δ := by
  have hh (i j : Fin m) (a b : Bool) := hx.2 i j a b
  simp only [pair hx,kernel_pair,add_sub_add_right_eq_sub] at hh
  refine ⟨?_,?_,?_⟩ <;> intro i j
  all_goals
    have h₁ := abs_le.mp (hh i j true true)
    have h₂ := abs_le.mp (hh i j true false)
    have h₃ := abs_le.mp (hh i j false true)
    have h₄ := abs_le.mp (hh i j false false)
    norm_num [sign] at h₁ h₂ h₃ h₄
    rw [abs_le]
    constructor <;> linarith

end SC.Recovery
