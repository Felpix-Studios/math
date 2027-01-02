import SphericalCodes.Trace.Pairing

/-! # Operator convergence and a uniform Hilbert–Schmidt bound imply weak convergence -/

noncomputable section
namespace SC.Kernel
open Filter
open scoped Topology

theorem weak_of_tendsto {A : ℕ → Op} {B : Op} {C : ℝ}
    (h : Tendsto A atTop (𝓝 B)) (hB : HS B)
    (ha : ∀ᶠ n in atTop, HS (A n) ∧ hs (A n) ≤ C) : Weak A B := by
  intro F hF
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε / 2 := half_pos hε
  have ht : Tendsto (fun m => (C + hs B) * hs (F * P m - F)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C + hs B)).mul hF.strong_right
  obtain ⟨m,hm⟩ := (ht.eventually_lt_const he).exists
  have hp : HS (P m) := by rw [← lift_one]; exact (lift_fin _).hs
  have hs : Tendsto (fun n => ‖A n - B‖ * hs (P m) * hs F) atTop (𝓝 0) := by
    simpa only [zero_mul] using ((tendsto_iff_norm_sub_tendsto_zero.mp h).mul_const
      (hs (P m))).mul_const (hs F)
  filter_upwards [ha,hs.eventually_lt_const he] with n hn hne
  have hd := hn.1.sub hB
  have h₁ : |pairing (A n - B) (F * P m)| < ε / 2 := by
    rw [← P_star m, ← pairing_mul_right hd hF]
    exact (pairing_le (hp.mul_left _) hF).trans_lt <|
      (mul_le_mul_of_nonneg_right (hs_mul_le_left _ hp) (hs_nonneg _)).trans_lt hne
  have h₂ : |pairing (A n - B) (F * P m - F)| < ε / 2 := by
    refine (pairing_le hd ((hF.mul_right _).sub hF)).trans_lt ?_
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (hs_nonneg _)) hm
    exact (hs_sub_le hn.1 hB).trans (add_le_add_left hn.2 _)
  rw [Real.dist_eq, ← pairing_sub hn.1 hB hF]
  rw [pairing_sub_right hd (hF.mul_right _) hF] at h₂
  exact abs_lt.mpr (by constructor <;> linarith [abs_lt.mp h₁,abs_lt.mp h₂])

end SC.Kernel
