import SphericalCodes.Rigidity.Centers

/-! # From a perfect matching to normalized data -/
noncomputable section
namespace SC.Rigidity
open scoped InnerProductSpace
open Finset
variable {d : ℕ}

theorem matched (X Y : Idx d → V d) (τ r : ℝ) (ht : 0 ≤ τ)
    (hmt : m d * τ ≤ 0.001) (hsr : s d ≤ r) (hr : r ≤ 0.000001)
    (hX : ∀ i, ⟪X i,X i⟫_ℝ = 1) (hY : ∀ i, ⟪Y i,Y i⟫_ℝ = 1)
    (hXX : ∀ i j, i ≠ j → ⟪X i,X j⟫_ℝ ≤ s d + τ)
    (hYY : ∀ i j, i ≠ j → ⟪Y i,Y j⟫_ℝ ≤ s d + τ)
    (hXY : ∀ i j, i ≠ j → ⟪X i,Y j⟫_ℝ ≤ s d + τ)
    (he : ∀ i, 1 + ⟪X i,Y i⟫_ℝ ≤ 512 * r) :
    ∃ (flip : Idx d → Bool) (p : Pair d),
      p.X = (fun i => if flip i then Y i else X i) ∧
      p.Y = (fun i => if flip i then X i else Y i) ∧
      p.τ = τ ∧ p.r = r ∧ (∀ i, p.e i = (1 + ⟪X i,Y i⟫_ℝ)/2) := by
  obtain ⟨f,q,hq,hsum,hrel⟩ := orient X Y
  let A := fun i => if f i then Y i else X i
  let B := fun i => if f i then X i else Y i
  have hA (i : Idx d) : ⟪A i,A i⟫_ℝ = 1 := by unfold A; split <;> [exact hY i; exact hX i]
  have hB (i : Idx d) : ⟪B i,B i⟫_ℝ = 1 := by unfold B; split <;> [exact hX i; exact hY i]
  have hYX (i j : Idx d) (h : i ≠ j) : ⟪Y i,X j⟫_ℝ ≤ s d + τ :=
    (real_inner_comm _ _).trans_le (hXY j i h.symm)
  have hAA (i j : Idx d) (h : i ≠ j) : ⟪A i,A j⟫_ℝ ≤ s d + τ := by
    unfold A; split <;> split; exacts [hYY i j h, hYX i j h, hXY i j h, hXX i j h]
  have hBB (i j : Idx d) (h : i ≠ j) : ⟪B i,B j⟫_ℝ ≤ s d + τ := by
    unfold B; split <;> split; exacts [hXX i j h, hXY i j h, hYX i j h, hYY i j h]
  have hAB (i j : Idx d) (h : i ≠ j) : ⟪A i,B j⟫_ℝ ≤ s d + τ := by
    unfold A B; split <;> split; exacts [hYX i j h, hYY i j h, hXX i j h, hXY i j h]
  have hdiag (i : Idx d) : ⟪A i,B i⟫_ℝ = ⟪X i,Y i⟫_ℝ := by
    unfold A B; split <;> [exact real_inner_comm _ _; rfl]
  have he' (i : Idx d) : (1 + ⟪A i,B i⟫_ℝ)/2 ≤ 256 * r := by
    rw [hdiag]; linarith [he i]
  let p : Pair d := ⟨A,B,q,τ,r,ht,hmt,hsr,hr,hA,hB,hAA,hBB,hAB,he',hq,hsum,hrel⟩
  refine ⟨f,p,rfl,rfl,rfl,rfl,fun i => ?_⟩
  rw [p.e_eq]
  change (1 + ⟪A i,B i⟫_ℝ)/2 = _
  rw [hdiag]

namespace Pair

lemma B_upper (p : Pair d) {X Y : Idx d → V d}
    (he : ∀ i, p.e i = (1 + ⟪X i,Y i⟫_ℝ)/2) :
    p.B ≤ (∑ i, (1 + ⟪X i,Y i⟫_ℝ))/2 + 1 := by
  have h : p.B ≤ ∑ i, (p.e i + s d) := by
    refine sum_le_sum fun i _ => ?_
    rw [Δ, abs_le]
    constructor <;> linarith [s_pos d, p.e_nn i]
  simp only [sum_add_distrib, sum_const_m, ms, he, ← sum_div] at h
  unfold w at h
  rw [sum_add_distrib, sum_const_m]
  linarith [s_pos d]

lemma exact_small (p : Pair d) (ht : p.τ = 0) (hB : p.B ≤ 20) :
    p.r * p.B₀ ≤ 0.0000205 := by
  rw [B₀, Ξ, ht, mul_zero, add_zero]
  linarith only [mul_le_mul_of_nonneg_right p.hr p.B_nn, hB]

lemma exact_zero (p : Pair d) (ht : p.τ = 0) (hB : p.B ≤ 20) : p.B₀ = 0 := by
  have hsmall := p.exact_small ht hB
  obtain ⟨L,hL⟩ := p.exists_L hsmall
  have h := p.total hsmall hL
  have hξ : p.Ξ = 0 := by rw [Ξ, ht, mul_zero]
  have h0 : p.B₀ = p.B := by rw [B₀, hξ, add_zero]
  rw [hξ, h0, ht] at h
  rw [h0]
  linarith only [h, p.B_nn, mul_le_mul_of_nonneg_right p.w_low p.B_nn,
    mul_le_mul_of_nonneg_right p.hr p.B_nn]

end Pair
end SC.Rigidity
