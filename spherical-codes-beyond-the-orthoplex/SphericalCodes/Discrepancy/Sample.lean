import SphericalCodes.Repeat.Pairing
import SphericalCodes.Limit.Defs

/-!
# Realizing prescribed paired blocks as a sample

The two sides of the code are in matching order. We apply the pairing
construction without an exceptional label, so the projection is zero.
-/

noncomputable section
open scoped RealInnerProductSpace
open EndStatement SC.Kernel SC.Limit
namespace SC.Discrepancy

variable {m d : ℕ} {X Y : Fin m → Space d} {s : ℝ}

theorem sample (hm : m = d+1) (hd : 16 ≤ d) (hs : 0 < s) (hs' : s < 1/8)
    (hc : Code (Sum.elim X Y) s) (hxy : ∀ i, 1 + ⟪X i,Y i⟫ ≤ (Real.sqrt d)⁻¹)
    (hatt : ∀ i j, i ≠ j → ⟪X i,Y j⟫ = s) (D A K : Mat m)
    (hD : ∀ i j, (if i = j then 1 else 0) -
      (⟪X i,X j⟫ - ⟪X i,Y j⟫ - ⟪Y i,X j⟫ + ⟪Y i,Y j⟫)/4 = D i j)
    (hA : ∀ i j, (⟪X i,X j⟫ - ⟪X i,Y j⟫ + ⟪Y i,X j⟫ - ⟪Y i,Y j⟫)/4 = A i j)
    (hK : ∀ i j, (⟪X i,X j⟫ + ⟪X i,Y j⟫ + ⟪Y i,X j⟫ + ⟪Y i,Y j⟫)/4 = K i j) :
    ∃ Z : Sample 2, Z.d = d ∧ Z.s = s ∧ Z.m = m ∧ Z.b = 0 ∧
      Z.D = lift D ∧ Z.A = lift A ∧ Z.K = lift K ∧
      ∃ i j, i ≠ j ∧ ⟪Z.x i,Z.x j⟫ = Z.s := by
  let u (i : Fin m) (a : Bool) := if a then X i else Y i
  have hu (i : Fin m) (a : Bool) : ⟪u i a,u i a⟫ = 1 := by
    cases a
    · exact hc.1 (.inr i)
    · exact hc.1 (.inl i)
  have ho (i j : Fin m) (a b : Bool) (h : (i,a) ≠ (j,b)) : ⟪u i a,u j b⟫ ≤ s := by
    cases a <;> cases b
    · exact hc.2 (.inr i) (.inr j) (by simpa using h)
    · exact hc.2 (.inr i) (.inl j) (by simp)
    · exact hc.2 (.inl i) (.inr j) (by simp)
    · exact hc.2 (.inl i) (.inl j) (by simpa using h)
  have hδ : (Real.sqrt d)⁻¹ ≤ 1/4 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (Real.le_sqrt_of_sq_le
      (by have h : (16:ℝ) ≤ d := by exact_mod_cast hd
          linarith))
  obtain ⟨x,hx,p,L,hl⟩ := Repeat.realize (b := 0) (d := d) (n := 2*d+2) u (by simp [Space])
    (by decide) (by omega) hs.le hs' hδ hu ho hxy
  have he (i j : Fin m) :
      Blocks.D L i j = D i j ∧ Blocks.A L i j = A i j ∧ Blocks.K L i j = K i j := by
    have hf (a b : Bool) := Blocks.four_identity L i j a b
    have h₁ := hf true true
    have h₂ := hf true false
    have h₃ := hf false true
    have h₄ := hf false false
    norm_num [Fixed.sign,hl,u] at h₁ h₂ h₃ h₄
    by_cases h : i = j <;> simp only [← hD,← hA,← hK,if_pos,h,ite_false] at h₁ h₂ h₃ h₄ ⊢ <;>
      refine ⟨?_,?_,?_⟩ <;> linarith
  have hD' : Blocks.D L = D := Matrix.ext fun i j => (he i j).1
  have hA' : Blocks.A L = A := Matrix.ext fun i j => (he i j).2.1
  have hK' : Blocks.K L = K := Matrix.ext fun i j => (he i j).2.2
  refine ⟨⟨d,s,x,hx,m,0,p,L⟩,rfl,rfl,rfl,rfl,congrArg lift hD',congrArg lift hA',
    congrArg lift hK',?_⟩
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨i,j,hij⟩ := exists_pair_ne (Fin m)
  refine ⟨p.e (.inl (.inl i)),p.e (.inl (.inr j)),p.e.injective.ne (by simp),?_⟩
  have hr : L.R = ⊥ := Submodule.finrank_eq_zero.mp L.dim
  have ht := hl i j true false
  rw [L.ip,hr] at ht
  change ⟪p.endpoint i true,p.endpoint j false⟫ = s
  simpa [u,hatt i j hij] using ht

end SC.Discrepancy
