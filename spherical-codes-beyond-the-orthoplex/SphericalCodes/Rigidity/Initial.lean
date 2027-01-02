import SphericalCodes.Rigidity.Circle
import SphericalCodes.Pairing.Extract
import SphericalCodes.Spectral.Finite
import SphericalCodes.Spectral.SVD

/-!
# The first perfect matching

We pair at −3/4 and use the normalized defect estimate to bound the
number of exceptions. On the exception block the spectral second-moment
bound supplies enough directions to contradict the circle lemma.
-/
noncomputable section
namespace SC.Rigidity
open Finset EndStatement
open scoped InnerProductSpace
variable {d b n : ℕ} {σ : ℝ} {x : Fin (2*d+2) → Space d}

def charge (σ a : ℝ) := a * (2 - a / (1 + σ))

lemma defect_ceiling (h : Code x σ) (i : Fin (2*d+2)) : defect x i ≤ 1 + σ := by
  let j : Fin (2*d+2) := ⟨0,by omega⟩
  let k : Fin (2*d+2) := ⟨1,by omega⟩
  have hjk : j ≠ k := by simp [j,k]
  by_cases hij : i = j
  · subst i; exact (defect_le x j k).trans (add_le_add_right (h.2 j k hjk) 1)
  · exact (defect_le x i j).trans (add_le_add_right (h.2 i j hij) 1)

lemma charge_bound (hd : 1000000 ≤ d) (hσ : 0 < σ)
    (hds : ((d:ℝ)+2)*σ ≤ 1.00000000001) (h : Code x σ) :
    (∑ i, charge σ (defect x i)) ≤ 147 ∧ (∑ i, defect x i) ≤ 147 := by
  exact Spectral.normalized (Matrix.gram ℝ x) d σ hd (Fintype.card_fin _) hσ hds
    (Matrix.posSemidef_gram ℝ x) (gram_rank_le x) h.1 h.2 (defect x)
    (defect_nonneg h) (fun i j _ => defect_le _ i j) (defect_ceiling h)

lemma small_ceiling (hd : 1000000 ≤ d) (hσ : 0 < σ)
    (hds : ((d:ℝ)+2)*σ ≤ 1.00000000001) : σ ≤ 0.000001 := by
  have hd' : (1000000:ℝ) ≤ d := by exact_mod_cast hd
  linarith only [hds, mul_le_mul_of_nonneg_right hd' hσ.le]

lemma circle_ceiling (hσ : 0 < σ) (hds : ((d:ℝ)+2)*σ ≤ 1.00000000001)
    (hsmall : σ ≤ 0.000001) (hn : n ≤ d + 1) :
    ((n:ℝ)+100)*σ ≤ 1.001 := by
  have hn' : (n:ℝ) ≤ (d:ℝ)+1 := by exact_mod_cast hn
  linarith only [hds, hsmall, mul_le_mul_of_nonneg_right hn' hσ.le]

lemma count_bad (P : Pairing x (1/4) n b) (hσ : 0 < σ) (h : Code x σ)
    (hb : (∑ i, charge σ (defect x i)) ≤ 147) : b ≤ 340 := by
  have hc (i : Fin (2*d+2)) : 0 ≤ charge σ (defect x i) := by
    have hu := (div_le_one (by positivity : 0 < 1 + σ)).mpr (defect_ceiling h i)
    exact mul_nonneg (defect_nonneg h i) (by linarith)
  have hf (j : Fin b) : 7/16 ≤ charge σ (defect x (P.e (.inr j))) := by
    let a := defect x (P.e (.inr j))
    have ha : 1/4 ≤ a := (P.far j).le
    have hu : a ≤ 1 + σ := defect_ceiling h _
    change 7/16 ≤ a * (2 - a / (1 + σ))
    rw [mul_sub, ← mul_div_assoc, le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le,
      div_le_iff₀ (by positivity : 0 < 1 + σ)]
    linarith only [mul_nonneg (sub_nonneg.mpr ha)
      (show 0 ≤ 2 * (1+σ) - a - 1/4 by linarith), hσ]
  rw [← Fintype.sum_equiv P.e (fun i => charge σ (defect x (P.e i)))
    (fun i => charge σ (defect x i)) (fun _ => rfl), Fintype.sum_sum_type] at hb
  have h1 := sum_le_sum (s := univ) fun j _ => hf j
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have h2 := sum_nonneg (s := univ) fun j _ => hc (P.e (.inl j))
  exact_mod_cast (show (b:ℝ) ≤ 340 by linarith only [h1,h2,hb])

lemma paired_sum (P : Pairing x (1/4) n b) (h : Code x σ)
    (hb : (∑ i, defect x i) ≤ 147) :
    (∑ i, (1 + ⟪P.X i,P.Y i⟫_ℝ)) ≤ 147/2 := by
  rw [← Fintype.sum_equiv P.e (fun i => defect x (P.e i)) (defect x) (fun _ => rfl),
    Fintype.sum_sum_type, Fintype.sum_sum_type] at hb
  simp only [P.left_min, P.right_min] at hb
  have hu := sum_nonneg (s := univ) fun i _ => defect_nonneg h (P.e (.inr i))
  unfold Pairing.X Pairing.Y
  linarith only [hu,hb]

lemma no_bad (P : Pairing x (1/4) n b) (h : Code x σ) (hσ : 0 < σ)
    (hds : ((d:ℝ)+2)*σ ≤ 1.00000000001) (hsmall : σ ≤ 0.000001)
    (hb : b ≤ 340) (hsum : (∑ i, (1 + ⟪P.X i,P.Y i⟫_ℝ)) ≤ 147/2) :
    b = 0 := by
  by_contra hb'
  have hcount := P.count
  have hneg (i j : Fin b) (_ : i ≠ j) : -0.75 ≤ ⟪P.Z i,P.Z j⟫_ℝ := by
    have hu := (P.far i).trans_le (defect_le _ _ (P.e (.inr j)))
    unfold Pairing.Z
    linarith
  have hz := P.zcode h
  have htrace := Spectral.unpaired_trace (Matrix.gram ℝ P.Z) σ
    (Matrix.posSemidef_gram ℝ P.Z) hz.1 hz.2 hneg
    (by rw [Fintype.card_fin]; exact hb) hσ hsmall
  rw [Fintype.card_fin] at htrace
  obtain ⟨F,hF,hrep⟩ := Spectral.unpaired_span P.Z hz.1 htrace
    (Nat.pos_of_ne_zero hb') (by rw [Nat.even_iff]; omega)
  have hclose (i : Fin n) : ⟪P.X i,P.Y i⟫_ℝ ≤ -0.75 := by linarith [P.xy i]
  have hc := (circle P.X P.Y P.Z F σ 0.75 (10*b) hσ
    (circle_ceiling hσ hds hsmall (by omega)) le_rfl (by positivity)
    (P.code h) hclose hsum (by omega) (by simpa only [real_inner_self_eq_norm_sq] using hrep)).1
  have hb1 : (b:ℝ) ≤ 340 := by exact_mod_cast hb
  linarith only [hc, hsmall, mul_le_mul_of_nonneg_right hb1 hσ.le]

lemma initial (hd : 1000000 ≤ d) (hσ : 0 < σ)
    (hds : ((d:ℝ)+2)*σ ≤ 1.00000000001) (h : Code x σ) :
    ∃ P : Pairing x (1/4) (d+1) 0,
      (∑ i, (1+⟪P.X i,P.Y i⟫_ℝ)) ≤ 147/2 ∧
      (∑ i, charge σ (1+⟪P.X i,P.Y i⟫_ℝ)) ≤ 147/2 := by
  have hsmall := small_ceiling hd hσ hds
  obtain ⟨n,b,⟨P⟩⟩ := extract h (by linarith : σ < 1/8) (le_refl (1/4))
  obtain ⟨hc,hb⟩ := charge_bound hd hσ hds h
  have hsum := paired_sum P h hb
  obtain rfl := no_bad P h hσ hds hsmall (count_bad P hσ h hc) hsum
  have hn : n = d+1 := by have := P.count; omega
  subst n
  refine ⟨P,hsum,?_⟩
  rw [← Fintype.sum_equiv P.e (fun i => charge σ (defect x (P.e i)))
    (fun i => charge σ (defect x i)) (fun _ => rfl), Fintype.sum_sum_type,
    Fintype.sum_sum_type] at hc
  simp only [P.left_min,P.right_min,Finset.univ_eq_empty, sum_empty, add_zero] at hc
  unfold Pairing.X Pairing.Y
  linarith only [hc]

end SC.Rigidity
