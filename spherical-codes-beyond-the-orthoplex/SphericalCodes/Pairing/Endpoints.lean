import SphericalCodes.Pairing.Basic

/-! # Estimates on endpoints and exceptional columns -/

noncomputable section
open EndStatement
open scoped RealInnerProductSpace
namespace SC.Pairing
variable {d n m b : ℕ} {s δ : ℝ} {x : Fin n → Space d}
variable (P : Pairing x δ m b) (h : Code x s)

def idx (i : Fin m) (a : Bool) : Fin n :=
  P.e (.inl (if a then .inl i else .inr i))

lemma endpoint_eq (i : Fin m) (a : Bool) : P.endpoint i a = x (P.idx i a) := by
  cases a <;> rfl

include h

theorem endpoint_le (i j : Fin m) (hij : i ≠ j) (a a' : Bool) :
    ⟪P.endpoint i a, P.endpoint j a'⟫ ≤ s := by
  rw [P.endpoint_eq, P.endpoint_eq]
  exact h.2 _ _ (by cases a <;> cases a' <;> simp [idx, hij])

theorem offZ (i : Fin m) (a : Bool) (j : Fin b) : ⟪P.Z j, P.endpoint i a⟫ ≤ s := by
  rw [P.endpoint_eq]
  exact h.2 _ _ (by simp [idx])

theorem wz (i : Fin m) (j : Fin b) : |⟪P.Z j, P.W i⟫| ≤ s - ⟪P.Z j, P.U i⟫ := by
  have h1 : ⟪P.Z j,P.X i⟫ ≤ s := P.offZ h i true j
  have h2 : ⟪P.Z j,P.Y i⟫ ≤ s := P.offZ h i false j
  rw [U,W,real_inner_smul_right,real_inner_smul_right,inner_add_right,inner_sub_right]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem ee (i : Fin m) (a a' : Bool) :
    ⟪P.endpoint i a, P.endpoint i a'⟫ =
      if a = a' then 1 else 2 * ‖P.U i‖^2 - 1 := by
  have hx : ⟪P.X i,P.X i⟫ = 1 := h.1 _
  have hy : ⟪P.Y i,P.Y i⟫ = 1 := h.1 _
  rw [P.center h]
  cases a <;> cases a' <;> simp only [endpoint, Bool.false_eq_true, ↓reduceIte, hx, hy, real_inner_comm (P.X i)] <;> norm_num

end SC.Pairing
