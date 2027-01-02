import SphericalCodes.Spectral.Directions
import SphericalCodes.Spectral.Frame
import SphericalCodes.Core.Minimum

/-! # The orthogonal complement of the affine-plane frame

The normalized columns of the complementary projection give one atom per
column of the frame. The simplex repetition of Section 6 takes care of
rounding and supplies the code in all larger dimensions.
-/

noncomputable section
namespace SC.Spectral.Frame
open Matrix Finset SC.Fixed EndStatement
open scoped RealInnerProductSpace
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {B : Matrix κ ι ℝ} {R p : ℝ}

private theorem ker_dim (hB : B * Bᵀ = R • (1 : Matrix κ κ ℝ)) (hR : 0 < R) :
    Module.finrank ℝ (toEuclideanLin B).ker + Fintype.card κ = Fintype.card ι := by
  have hr : (toEuclideanLin B).range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro y
    refine ⟨WithLp.toLp 2 (Bᵀ *ᵥ (R⁻¹ • y.ofLp)), ?_⟩
    rw [toLpLin_apply, WithLp.ofLp_toLp, mulVec_mulVec, hB, smul_mulVec, one_mulVec,
      smul_inv_smul₀ hR.ne', WithLp.toLp_ofLp]
  have hd := (toEuclideanLin B).finrank_range_add_finrank_ker
  rw [hr, finrank_top, finrank_euclideanSpace, finrank_euclideanSpace] at hd
  omega

private theorem projection (hB : B * Bᵀ = R • (1 : Matrix κ κ ℝ)) :
    ∃ y : ι → (toEuclideanLin B).ker, ∀ i j, ⟪y i, y j⟫ =
      R * (R * (if i = j then 1 else 0) - (Bᵀ * B) i j) := by
  let M := R • (1 : Matrix ι ι ℝ) - Bᵀ * B
  have hm : B * M = 0 := by
    rw [show M = R • (1 : Matrix ι ι ℝ) - Bᵀ * B from rfl, Matrix.mul_sub, ← Matrix.mul_assoc,
      hB, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, sub_self]
  have he : Mᵀ * M = R • M := by
    have ht : Mᵀ = R • (1 : Matrix ι ι ℝ) - Bᵀ * B := by
      unfold M
      rw [transpose_sub, transpose_smul, transpose_one, transpose_mul, transpose_transpose]
    rw [ht, sub_mul, Matrix.mul_assoc, hm, Matrix.mul_zero, sub_zero,
      Matrix.smul_mul, one_mul]
  let y (i : ι) : (toEuclideanLin B).ker := ⟨WithLp.toLp 2 (M.col i), by
    rw [LinearMap.mem_ker, toLpLin_apply, WithLp.ofLp_toLp, ← mulVec_single_one,
      mulVec_mulVec, hm, zero_mulVec]
    rfl⟩
  refine ⟨y, fun i j => ?_⟩
  calc
    _ = (Mᵀ * M) i j := by
      simp [y, Submodule.coe_inner, EuclideanSpace.inner_toLp_toLp, dotProduct, mul_apply, mul_comm]
    _ = _ := by
      rw [he]
      simp [M, one_apply]

private theorem inner_bound {c v : ℝ} {a b : Bool}
    (hc : 0 ≤ c)
    (hv : |v| ≤ 1) : sign a * sign b * (c * v) ≤ c := by
  have h := mul_le_mul_of_nonneg_left hv hc
  apply le_trans (le_abs_self _)
  have ha : |sign a| = 1 := by cases a <;> simp [sign]
  have hb : |sign b| = 1 := by cases b <;> simp [sign]
  simpa [abs_mul, ha, hb, abs_of_nonneg hc] using h

/-- The atom data attached to any such tight frame. -/
theorem table (hB : B * Bᵀ = R • (1 : Matrix κ κ ℝ)) (hR : 0 < R) (hp : p < R)
    (hd : ∀ i, (Bᵀ * B) i i = p) (ho : ∀ i j, i ≠ j → |(Bᵀ * B) i j| ≤ 1)
    (hn : 0 < Fintype.card ι) :
    ∃ T : Table (Fintype.card κ) ((Fintype.card ι : ℝ) / (R - p)),
      Fintype.card T.I = Fintype.card ι ∧ ∀ i, T.x i false = -T.x i true := by
  obtain ⟨y,hy⟩ := projection hB
  let N := (Fintype.card ι : ℝ)
  let c := N / (R - p)
  have hN : 0 < N := by unfold N; exact_mod_cast hn
  have hL := sub_pos.mpr hp
  have hc : 0 < c := div_pos hN hL
  let x (i : ι) (a : Bool) := (sign a * Real.sqrt (c / R)) • y i
  have hx (i j : ι) (a b : Bool) : ⟪x i a, x j b⟫ =
      sign a * sign b * (c * (R * (if i = j then 1 else 0) - (Bᵀ * B) i j)) := by
    unfold x
    have hsml (v w : (toEuclideanLin B).ker) (l r : ℝ) :
        ⟪l • v, r • w⟫ = l * (r * ⟪v,w⟫) :=
      (real_inner_smul_left v (r • w) l).trans (congrArg (l * ·) (real_inner_smul_right v w r))
    rw [hsml, hy]
    have hs : (Real.sqrt (c / R)) ^ 2 * R = c := by
      rw [Real.sq_sqrt (div_pos hc hR).le, div_mul_cancel₀ _ hR.ne']
    linear_combination
      (sign a * sign b * (R * (if i = j then 1 else 0) - (Bᵀ * B) i j)) * hs
  refine ⟨{ I := ι, V := (toEuclideanLin B).ker, dim := (ker_dim hB hR).le,
            p := fun _ => N⁻¹, pos := fun _ => inv_pos.mpr hN, mass := ?_,
            x := x, bound := ?_ }, rfl, fun i => by simp [x,sign]⟩
  · rw [sum_const, card_univ, nsmul_eq_mul]
    exact (mul_inv_cancel₀ hN.ne').le
  intro i j a b
  rw [hx]
  by_cases hij : i = j
  · subst j
    simp only [if_true, hd, mul_one, div_inv_eq_mul]
    rw [show c * (R - p) = N from div_mul_cancel₀ _ hL.ne']
    exact le_add_of_nonneg_left hc.le
  simp only [if_neg hij, mul_zero, zero_sub, add_zero]
  exact inner_bound hc.le (by simpa only [abs_neg] using ho i j hij)

/-- Finite upper bound from `ℓ` slope classes of the affine plane of order `p`. -/
theorem upper_absolute {p ℓ d k : ℕ} (hprime : p.Prime) (hmod : p % 4 = 3)
    (hl : 0 < ℓ) (hlp : ℓ ≤ p) (hk : k ≤ 2*p^2) (hd : 2 * (ℓ * (p * (p + 1))) < d) :
    Directions d (d+(k+1)/2) (
      ((ℓ:ℝ) * (p * (p+1)) / (ℓ * (p+1) - p)) / (d - 2 * (ℓ * (p * (p+1))))) := by
  let _ : Fact p.Prime := ⟨hprime⟩
  let f : Fin ℓ → ZMod p := (Fintype.equivFin (ZMod p)).symm ∘
    Fin.castLE (show ℓ ≤ Fintype.card (ZMod p) by simpa [ZMod.card] using hlp)
  have hf : Function.Injective f := (Fintype.equivFin (ZMod p)).symm.injective.comp
    (Fin.castLE_injective _)
  have hp : 0 < p := hprime.pos
  have he : Fintype.card (ZMod p) % 4 = 3 := by rwa [ZMod.card]
  have hN : Fintype.card (Fin ℓ × ZMod p × Option (ZMod p)) = ℓ * (p * (p + 1)) := by
    simp [ZMod.card]
  have hNc : Fintype.card (ZMod p × ZMod p) = p ^ 2 := by simp [ZMod.card, sq]
  have hR : 0 < (Fintype.card (Fin ℓ) : ℝ) * (Fintype.card (ZMod p) + 1) := by
    rw [Fintype.card_fin]; positivity
  have hL : (Fintype.card (ZMod p) : ℝ) <
      (Fintype.card (Fin ℓ) : ℝ) * (Fintype.card (ZMod p) + 1) := by
    rw [Fintype.card_fin, ZMod.card]
    have hl' : (1:ℝ) ≤ ℓ := by exact_mod_cast hl
    nlinarith [mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg (α := ℝ) p)]
  obtain ⟨T,hT,hopp⟩ := table (frame_rows he f) hR hL (frame_diag he f) (frame_off he f hf)
    (by rw [hN]; positivity)
  have hT' := opposite (d := d) T (by rw [hNc]; positivity)
    (div_nonneg (by positivity) (sub_nonneg.mpr hL.le)) (by rwa [hT, hN]) hopp
  rw [hT, hN, hNc, Fintype.card_fin, ZMod.card] at hT'
  push_cast at hT'
  exact hT'.mono (by omega) le_rfl

theorem upper {p ℓ d k : ℕ} (hprime : p.Prime) (hmod : p % 4 = 3)
    (hl : 0 < ℓ) (hlp : ℓ ≤ p) (hk : k ≤ 2*p^2) (hd : 2 * (ℓ * (p * (p + 1))) < d) :
    ρ d (2*d+k) ≤
      ((ℓ:ℝ) * (p * (p+1)) / (ℓ * (p+1) - p)) / (d - 2 * (ℓ * (p * (p+1)))) := by
  have hp := hprime.pos
  have hn : 0 < ℓ * (p * (p+1)) := by positivity
  exact (upper_absolute hprime hmod hl hlp hk hd).rho (by omega)

end SC.Spectral.Frame
