import SphericalCodes.Rigidity.Mixtures

/-!
# Excluding a second relation

This version of the circle lemma uses squared constants K = C_F² and
unnormalized coefficients. It also applies to a slightly raised ceiling.
-/
noncomputable section
namespace SC.Rigidity
open scoped InnerProductSpace
open Finset EndStatement
variable {n b d : ℕ}

namespace Directions

private lemma numerical (σ c K W T M A : ℝ) (hs : 0 < σ)
    (hW : 0 < W) (hA : 0 ≤ A) (hc : c * A ≤ W)
    (hT : 1.21 * σ * T^2 ≤ W) (hM : M^2 ≤ K * (4 * (σ * T^2 + A)))
    (h : W ≤ σ * (T + M/2)^2)
    (hk : K * σ ≤ 0.004) (hk' : K * σ ≤ 0.0048 * c) : False := by
  have hm : σ * M^2 ≤ 0.0325 * W := by
    linarith only [hW,hc,hT,mul_le_mul_of_nonneg_left hM hs.le,
      mul_le_mul_of_nonneg_right hk (mul_nonneg hs.le (sq_nonneg T)),
      mul_le_mul_of_nonneg_right hk' hA]
  linarith only [h,hW,hT,hm,mul_nonneg hs.le (sq_nonneg (2*T - 10*M))]

lemma obstruction (X X' : Fin n → V d) (Y : Fin b → V d) (q : Fin n → ℝ)
    (g : Fin b → ℝ) (σ c K : ℝ) (hσ : 0 < σ) (hc : 0.75 ≤ c) (hK : 0 ≤ K)
    (hq : ∀ i, 0 ≤ q i) (hX : ∀ i, ⟪X i,X i⟫_ℝ = 1) (hX' : ∀ i, ⟪X' i,X' i⟫_ℝ = 1)
    (hXX : ∀ i j, i ≠ j → ⟪X i,X j⟫_ℝ ≤ σ)
    (hX'X' : ∀ i j, i ≠ j → ⟪X' i,X' j⟫_ℝ ≤ σ)
    (hXX' : ∀ i j, i ≠ j → ⟪X i,X' j⟫_ℝ ≤ σ)
    (hXY : ∀ i j, ⟪X i,Y j⟫_ℝ ≤ σ) (hX'Y : ∀ i j, ⟪X' i,Y j⟫_ℝ ≤ σ)
    (hYY : ∀ i j, i ≠ j → ⟪Y i,Y j⟫_ℝ ≤ σ)
    (hclose : ∀ i, ⟪X i,X' i⟫_ℝ ≤ -c)
    (hW : 1000000 ≤ (∑ i, -⟪X i,X' i⟫_ℝ * q i ^ 2))
    (hT : 1.21 * σ * total q ^ 2 ≤ 1000000)
    (hg : mix Y g = mix X q - mix X' q)
    (hg' : (∑ i, |g i|)^2 ≤ K * ⟪mix X q - mix X' q,mix X q - mix X' q⟫_ℝ) :
    0.0036 < K * σ ∧ (0.999 ≤ c → 1/256 < K * σ) := by
  let T := total q
  let A := ∑ i, q i ^ 2
  let W := ∑ i, -⟪X i,X' i⟫_ℝ * q i ^ 2
  let M := ∑ i, |g i|
  have hA : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have hWA : c * A ≤ W := by
    unfold A W
    rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by linarith [hclose i]) (sq_nonneg _)
  have hM : M^2 ≤ K * (4 * (σ * T^2 + A)) := by
    refine hg'.trans (mul_le_mul_of_nonneg_left ?_ hK)
    have hu := mix_same X X q σ hq hXX hσ
    have hv := mix_same X' X' q σ hq hX'X' hσ
    simp only [hX, hX', one_mul] at hu hv
    have hp : 0 ≤ ⟪mix X q + mix X' q,mix X q + mix X' q⟫_ℝ := real_inner_self_nonneg
    simp only [inner_add_left, inner_add_right] at hp
    simp only [inner_sub_left, inner_sub_right, T, A]
    linarith only [hp,hu,hv]
  have h : W ≤ σ * (T + M/2)^2 := by
    have hu := mix_same X X' q σ hq hXX' hσ
    have hl := mix_lower X X' Y q g σ hq hσ hXY hX'Y hYY hg
    simp only [W,T,M,neg_mul,sum_neg_distrib]
    linarith only [hu,hl]
  have hw : 0 < W := lt_of_lt_of_le (by norm_num) hW
  have hn := numerical σ c K W T M A hσ hw hA hWA (hT.trans hW) hM h
  constructor
  · by_contra! hk
    exact hn (by linarith) (by linarith)
  · intro hc'
    by_contra! hk
    exact hn (by linarith) (by linarith)

lemma reciprocal_sum (X X' : Fin n → V d) (σ c : ℝ) (hσ : 0 < σ)
    (hσ' : ((n : ℝ) + 100) * σ ≤ 1.001) (hc : 0.75 ≤ c)
    (hX : ∀ i, ⟪X i,X i⟫_ℝ = 1) (hX' : ∀ i, ⟪X' i,X' i⟫_ℝ = 1)
    (hclose : ∀ i, ⟪X i,X' i⟫_ℝ ≤ -c)
    (hsum : (∑ i, (1 + ⟪X i,X' i⟫_ℝ)) ≤ 147/2) :
    σ * (∑ i, 1 / (-⟪X i,X' i⟫_ℝ)) ≤ 1.001 := by
  have hu : (∑ i, 1 / (-⟪X i,X' i⟫_ℝ)) ≤
      ∑ i, (1 + (4/3) * (1 + ⟪X i,X' i⟫_ℝ)) := by
    apply sum_le_sum
    intro i _
    have h := real_inner_mul_inner_self_le (X i) (X' i)
    rw [hX,hX'] at h
    have h1 : 0 ≤ 1 + ⟪X i,X' i⟫_ℝ := by nlinarith
    rw [div_le_iff₀ (by linarith [hclose i])]
    linarith only [mul_nonneg h1 (show 0 ≤ -⟪X i,X' i⟫_ℝ - 0.75 by linarith [hclose i])]
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hu
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (by linarith only [hu, hsum] :
    (∑ i, 1 / (-⟪X i,X' i⟫_ℝ)) ≤ (n:ℝ) + 100) hσ.le).trans hσ'

end Directions

open Directions

/-- The circle lemma with squared representation constant K. -/
theorem circle {m : ℕ} (X X' : Fin m → Space d) (Y : Fin b → Space d)
    (F : Submodule ℝ (Space d)) (σ c K : ℝ) (hσ : 0 < σ)
    (hσ' : ((m : ℝ) + 100) * σ ≤ 1.001) (hc : 0.75 ≤ c) (hK : 0 ≤ K)
    (hcode : Code (Sum.elim (Sum.elim X X') Y) σ)
    (hclose : ∀ i, ⟪X i,X' i⟫_ℝ ≤ -c)
    (hsum : (∑ i, (1 + ⟪X i,X' i⟫_ℝ)) ≤ 147/2)
    (hdim : d + 2 ≤ m + Module.finrank ℝ F)
    (hrep : ∀ z : Space d, z ∈ F → ∃ g : Fin b → ℝ, (∑ j, g j • Y j) = z ∧
      (∑ j, |g j|)^2 ≤ K * ⟪z,z⟫_ℝ) :
    0.0036 < K * σ ∧ (0.999 ≤ c → 1/256 < K * σ) := by
  have hX (i : Fin m) : ⟪X i,X i⟫_ℝ = 1 := hcode.1 (.inl (.inl i))
  have hX' (i : Fin m) : ⟪X' i,X' i⟫_ℝ = 1 := hcode.1 (.inl (.inr i))
  let β := fun i => -⟪X i,X' i⟫_ℝ
  have hβ (i : Fin m) : 0 < β i := by unfold β; linarith [hclose i]
  obtain ⟨a,hF,hW,hT⟩ := relation (fun i => X i - X' i) β F hdim hβ σ hσ
    (reciprocal_sum X X' σ c hσ hσ' hc hX hX' hclose hsum)
  let q := fun i => |a i|
  let A := fun i => if a i < 0 then X' i else X i
  let B := fun i => if a i < 0 then X i else X' i
  have he : mix A q - mix B q = ∑ i, a i • (X i - X' i) := by
    unfold mix
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← smul_sub]
    by_cases h : a i < 0
    · simp [A,B,q,h,abs_of_neg h,← smul_neg]
    · simp [A,B,q,h,abs_of_nonneg (le_of_not_gt h)]
  obtain ⟨g,hg,hg'⟩ := hrep (mix A q - mix B q) (he.symm ▸ hF)
  have hXX (i j : Fin m) (h : i ≠ j) : ⟪X i,X j⟫_ℝ ≤ σ :=
    hcode.2 (.inl (.inl i)) (.inl (.inl j)) (by simpa using h)
  have hX'X' (i j : Fin m) (h : i ≠ j) : ⟪X' i,X' j⟫_ℝ ≤ σ :=
    hcode.2 (.inl (.inr i)) (.inl (.inr j)) (by simpa using h)
  have hXX' (i j : Fin m) : ⟪X i,X' j⟫_ℝ ≤ σ :=
    hcode.2 (.inl (.inl i)) (.inl (.inr j)) (by simp)
  have hX'X (i j : Fin m) : ⟪X' i,X j⟫_ℝ ≤ σ :=
    hcode.2 (.inl (.inr i)) (.inl (.inl j)) (by simp)
  have hXY (i : Fin m) (j : Fin b) : ⟪X i,Y j⟫_ℝ ≤ σ :=
    hcode.2 (.inl (.inl i)) (.inr j) (by simp)
  have hX'Y (i : Fin m) (j : Fin b) : ⟪X' i,Y j⟫_ℝ ≤ σ :=
    hcode.2 (.inl (.inr i)) (.inr j) (by simp)
  have hAB (i : Fin m) : ⟪A i,B i⟫_ℝ = ⟪X i,X' i⟫_ℝ := by
    unfold A B; split <;> [exact real_inner_comm _ _; rfl]
  refine obstruction A B Y q g σ c K hσ hc hK (fun _ => abs_nonneg _)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hT hg hg'
  · intro i; unfold A; split <;> [exact hX' i; exact hX i]
  · intro i; unfold B; split <;> [exact hX i; exact hX' i]
  · intro i j h; unfold A; split <;> split
    exacts [hX'X' i j h,hX'X i j,hXX' i j,hXX i j h]
  · intro i j h; unfold B; split <;> split
    exacts [hXX i j h,hXX' i j,hX'X i j,hX'X' i j h]
  · intro i j h; unfold A B; split <;> split
    exacts [hX'X i j,hX'X' i j h,hXX i j h,hXX' i j]
  · intro i j; unfold A; split <;> [exact hX'Y i j; exact hXY i j]
  · intro i j; unfold B; split <;> [exact hXY i j; exact hX'Y i j]
  · intro i j h; exact hcode.2 (.inr i) (.inr j) (by simpa using h)
  · intro i; rw [hAB]; exact hclose i
  · simpa only [q, β, hAB, sq_abs] using hW

end SC.Rigidity
