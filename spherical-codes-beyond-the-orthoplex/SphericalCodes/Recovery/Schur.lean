import SphericalCodes.Recovery.Projected
import SphericalCodes.Recovery.Realize
import SphericalCodes.Kernel.Defs
import SphericalCodes.Fixed.Setup

/-!
# The finite rank budget

Use the partial inverse to lift each center into the difference
space. The residual contributes its original finite rank. For the
other directions we subtract corrections orthogonal to the selected
space, paying a quadratic error in the upper bounds.
-/

noncomputable section
open scoped RealInnerProductSpace Classical
open Module ContinuousLinearMap SC.Kernel SC.Fixed
namespace SC.Recovery

variable {h : ℕ} {D A K R Q : Op}

def direction (A Q : Op) (f : H) (a : Bool) : H :=
  Q (star A f) + sign a • f

def signed (D A K : Op) (a b : Bool) : Op :=
  K + sign a • star A + sign b • A - (sign a * sign b) • D

lemma direction_image (H₀ : Schur h D A K R Q) (f : H) (a : Bool) :
    (1-D) (direction A Q f a) = star A f + sign a • (f - D f) := by
  have hp : R * star A = 0 := by
    simpa only [star_mul, H₀.inv.pstar, star_zero] using congrArg star H₀.ap
  rw [direction, map_add, map_smul, ← mul_apply_eq_comp, H₀.inv.tq]
  rw [sub_apply, one_apply_eq_self, ← mul_apply_eq_comp, hp, zero_apply, sub_zero,
    sub_apply, one_apply_eq_self]

lemma direction_pair (H₀ : Schur h D A K R Q) (f g : H) (a b : Bool) :
    ⟪direction A Q f a, (1-D) (direction A Q g b)⟫ +
      ⟪f,(K - A * Q * star A) g⟫ =
    ⟪f,signed D A K a b g⟫ + sign a * sign b * ⟪f,g⟫ := by
  have hq : ⟪Q (star A f),star A g⟫ = ⟪f, A (Q (star A g))⟫ := by
    nth_rw 1 [← H₀.inv.qstar]
    simp only [star_eq_adjoint, adjoint_inner_left]
  have ht : ⟪Q (star A f),g - D g⟫ = ⟪f,A g⟫ := by
    change ⟪Q (star A f),(1-D) g⟫ = _
    rw [← H₀.pos.isSymmetric.apply_clm, ← mul_apply_eq_comp, H₀.inv.tq]
    have hp : R * star A = 0 := by
      simpa only [star_mul, H₀.inv.pstar, star_zero] using congrArg star H₀.ap
    rw [sub_apply,one_apply_eq_self,← mul_apply_eq_comp,hp,zero_apply,sub_zero,
      star_eq_adjoint,adjoint_inner_left]
  rw [direction_image H₀, direction, inner_add_left, inner_add_right,
    real_inner_smul_right, ht, hq]
  simp only [signed, add_apply, sub_apply, smul_apply, mul_apply_eq_comp,
    inner_add_right, inner_sub_right, real_inner_smul_left,real_inner_smul_right]
  ring

variable {S : Submodule ℝ H} [FiniteDimensional ℝ S]

omit [FiniteDimensional ℝ S] in
lemma corrected_pair {δ : ℝ} (H₀ : Schur h D A K R Q)
    (f g x y : H) (a b : Bool)
    (hx : x ∈ Sᗮ) (hy : y ∈ Sᗮ)
    (hfx : (1-D) (direction A Q f a - x) ∈ S)
    (hn : ‖x‖ ≤ 2*δ) (hd : 0 ≤ δ)
    (ht : ∀ z ∈ Sᗮ, |⟪z,(1-D) (direction A Q g b)⟫| ≤ ‖z‖ * δ) :
    |⟪direction A Q f a - x, (1-D) (direction A Q g b - y)⟫ +
      ⟪f,(K - A * Q * star A) g⟫ -
      (⟪f,signed D A K a b g⟫ + sign a * sign b * ⟪f,g⟫)| ≤ 2*δ^2 := by
  have ho : ⟪direction A Q f a - x,(1-D) y⟫ = 0 := by
    rw [← H₀.pos.isSymmetric.apply_clm]
    exact (S.mem_orthogonal _).mp hy _ hfx
  rw [map_sub,inner_sub_right,ho,sub_zero,inner_sub_left,← direction_pair H₀]
  rw [show ∀ u v w : ℝ, u - v + w - (u + w) = -v from fun _ _ _ => by ring, abs_neg]
  exact (ht _ hx).trans (by nlinarith)

variable {I : Type} [Fintype I]

lemma rank_add_le (M N : Matrix I I ℝ) : (M+N).rank ≤ M.rank + N.rank := by
  simp only [Matrix.rank_eq_finrank_span_cols]
  let X := Submodule.span ℝ (Set.range M.col)
  let Y := Submodule.span ℝ (Set.range N.col)
  have h : Submodule.span ℝ (Set.range (M+N).col) ≤ X ⊔ Y := by
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,Submodule.subset_span (Set.mem_range_self i),
      _,Submodule.subset_span (Set.mem_range_self i),rfl⟩
  refine (Submodule.finrank_mono h).trans ?_
  exact (Nat.le_add_right _ _).trans (Submodule.finrank_sup_add_finrank_inf_eq X Y).le

lemma projected_rank (H₀ : Schur h D A K R Q) (hs : Small D S) (f x : I → H)
    (hx : ∀ i, (1-D) (x i) ∈ S) :
    (form (1-D) x + form (K - A * Q * star A) f).rank + h ≤ finrank ℝ S := by
  let N := R.toLinearMap.range
  let F := K - A * Q * star A
  have : FiniteDimensional ℝ N := H₀.pfin
  have : FiniteDimensional ℝ F.toLinearMap.range := H₀.ffin
  have hn : ∀ y ∈ N, (1-D) y = 0 := by
    rintro _ ⟨y,rfl⟩
    change ((1-D)*R) y = 0
    rw [H₀.inv.tp, zero_apply]
  have hmem : ∀ i, (1-D) (x i) ∈ S ⊓ Nᗮ := by
    intro i
    refine ⟨hx i, (N.mem_orthogonal _).mpr ?_⟩
    intro y hy
    rw [← H₀.pos.isSymmetric.apply_clm, hn y hy, inner_zero_left]
  have hf : ∀ i, F (f i) ∈ F.toLinearMap.range := fun i => ⟨_,rfl⟩
  have hb := (rank_add_le _ _).trans
    (add_le_add (form_rank _ hmem) (form_rank _ hf))
  have hd : finrank ℝ F.toLinearMap.range ≤ finrank ℝ N - h := H₀.deficit
  have hh : h ≤ finrank ℝ N := H₀.nullity
  have hu := hs.dimension N hn
  exact (Nat.add_le_add_right hb h).trans (by omega)

end SC.Recovery
