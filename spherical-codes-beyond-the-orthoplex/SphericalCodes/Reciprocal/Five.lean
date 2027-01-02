import SphericalCodes.Reciprocal.Labelled
import SphericalCodes.Sharpness.Five
import SphericalCodes.Sharpness.Repeat

/-! # Sharpness at every finite ceiling along the five-cycle family -/
noncomputable section
namespace SC.Reciprocal
open Matrix SC.Rigidity EndStatement
open scoped RealInnerProductSpace
variable {n d : ℕ}

lemma five_parameter (hn : 0 < n) (hm : 5*n = d+1) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ V : Matrix (Idx d) (Idx d) ℝ, Admissible V (2*t/m d) := by
  obtain ⟨V,hV⟩ := Sharpness.five ht ht'
  rw [show m d = ((d+1 : ℕ):ℝ) by simp [m]]
  unfold Idx
  rw [← hm,Nat.cast_mul,div_mul_eq_div_div]
  norm_num
  exact ⟨_,Sharpness.expand_admissible hn hV⟩

/-- Every ceiling in the interval is attained, with equality in the
stability estimate. For at least two repetitions the matching is intrinsic. -/
theorem five_interval (hn : 0 < n) (hm : 5*n = d+1) {σ : ℝ}
    (hs : s d ≤ σ) (hu : σ ≤ 1 / (d:ℝ)) :
    ∃ X Y : Idx d → Space d, Code (Sum.elim X Y) σ ∧
      (∀ i j, i ≠ j → ⟪X i,Y j⟫ = σ) ∧
      (∑ i, |‖center X Y i‖^2 - s d|) = m d * d * (σ - s d) / 2 ∧
      (2 ≤ n → ∀ i j, i ≠ j → ∀ b c,
        ⟪X i,Y i⟫ < ⟪endpoint X Y (i,b),endpoint X Y (j,c)⟫) := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hσ : 0 < σ := (s_pos _).trans_le hs
  let t := (1/σ - d)/2
  have ht : 0 ≤ t := by
    have h : (d:ℝ) ≤ 1/σ := (le_div_iff₀ hσ).mpr (by linarith only [(le_div_iff₀ hd).mp hu])
    unfold t; linarith
  have ht' : t ≤ 1 := by
    have h : 1/σ ≤ (d:ℝ) + 2 := (div_le_iff₀ hσ).mpr
      (by linarith only [(div_le_iff₀ (by positivity : 0 < (d:ℝ)+2)).mp hs])
    unfold t; linarith
  obtain ⟨V,p⟩ := five_parameter hn hm ht ht'
  have hc : 2 ≤ Fintype.card (Idx d) := by rw [Fintype.card_fin]; omega
  have hm' : 0 < m d := zero_lt_one.trans_le (m_ge d)
  have hσ' : ceiling (m d) (2*t/m d) = σ := by
    rw [ceiling,mul_div_cancel₀ _ hm'.ne',show m d - 1 + 2*t = 1/σ by unfold m t; ring,
      one_div,one_div,inv_inv]
  obtain ⟨_,X,Y,hg,hc',ha⟩ := construction p hc (Fintype.card_fin (d+1))
  have hh := (sharpness p hc hg).2
  rw [card,hσ'] at hc' ha hh
  rw [show m d - 1 = (d:ℝ) by unfold m; ring,
    show 1/(m d + 1) = s d by unfold m s; ring] at hh
  exact ⟨X,Y,hc',ha,hh,fun _ _ _ hij => intrinsic (by rw [Fintype.card_fin]; omega) p hg hij⟩

end SC.Reciprocal
