import SphericalCodes.Limit.Compact
import SphericalCodes.Residual.Lift
import SphericalCodes.Residual.Limit
import SphericalCodes.Trace.Loss

/-!
# Every operator limit is admissible

The clipped blocks supply bounds and compactness. The rank and trace
arguments use the original projected matrices throughout.
-/

noncomputable section
namespace SC.Limit
open Kernel Filter EndStatement ContinuousLinearMap
open scoped RealInnerProductSpace Topology Matrix

variable {h k : ℕ} {X : ℕ → Sample k} {D A K : Op} {c : ℝ}

structure Conclusion (X : ℕ → Sample k) (h : ℕ) (c : ℝ) (D A K : Op) : Prop where
  admissible : Admissible h c D A K
  weakD : Weak (fun n => (X n).D) D
  weakA : Weak (fun n => (X n).A) A
  weakK : Weak (fun n => (X n).K) K
  strongK : Strong (fun n => (X n).K) K
  trace : TraceLoss X A K
  traceClass : BddAbove (traces K)
  range : 0 ≤ tr K ∧ tr K ≤ c

lemma center_upper (hs : ∀ σ τ : ℝ, |σ| = 1 → |τ| = 1 →
    Upper (K + σ • star A + τ • A - (σ*τ) • D) c) : Upper K c := by
  intro f g hf hg
  have h1 := hs 1 1 (by norm_num) (by norm_num) f g hf hg
  have h2 := hs 1 (-1) (by norm_num) (by norm_num) f g hf hg
  have h3 := hs (-1) 1 (by norm_num) (by norm_num) f g hf hg
  have h4 := hs (-1) (-1) (by norm_num) (by norm_num) f g hf hg
  simp only [add_apply,sub_apply,smul_apply,inner_add_right,inner_sub_right,
    real_inner_smul_right] at h1 h2 h3 h4
  linarith

lemma Sample.signed (Z : Sample k) (hm : 0 < Z.m) (hs : 0 < Z.s)
    (σ τ : ℝ) (hσ : |σ| = 1) (hτ : |τ| = 1) :
    Upper (Z.K + σ • star Z.A + τ • Z.A - (σ*τ) • Z.D - Z.err) (Z.m * Z.s) := by
  rw [Sample.K,Sample.A,Sample.D,Sample.err,← lift_transpose,← lift_smul,← lift_smul,
    ← lift_smul,← lift_add,← lift_add,← lift_sub,← lift_sub]
  refine upper_lift hm fun i j => ?_
  have ht := Blocks.four_le Z.Y Z.code hs.le i j hσ hτ
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.transpose_apply,
    smul_eq_mul,Blocks.common,Matrix.of_apply]
  linarith only [ht,Blocks.error_nn Z.Y hs.le i j,
    abs_nonneg (Blocks.K Z.Y i j - Blocks.clip Z.s (Blocks.K Z.Y i j))]

lemma signs (hr : Regime X c) (hp : 0 < k) (hc : Converges X D A K)
    (σ τ : ℝ) (hσ : |σ| = 1) (hτ : |τ| = 1) :
    Upper (K + σ • star A + τ • A - (σ*τ) • D) c := by
  have he : Tendsto (fun n => (X n).err) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => norm_le_hs
      (lift_fin (Blocks.common (X n).Y)).hs) (hr.error hp)
  have ht := (((hc.k.add (hc.a.star.const_smul σ)).add
    (hc.a.const_smul τ)).sub (hc.d.const_smul (σ*τ))).sub he
  rw [sub_zero] at ht
  refine upper_limit ht (hr.ms hp) ?_
  filter_upwards [hr.m_pos hp,hr.s_pos hp] with n hm hs
  exact (X n).signed hm hs σ τ hσ hτ

theorem forward (hh : 1 ≤ h) (hk : k = 2*h-1 ∨ k = 2*h)
    (hr : Regime X c) (hc : Converges X D A K) : Conclusion X h c D A K := by
  have hp : 0 < k := by omega
  have hD := hr.properties hp .diff hc.d
  have hA := hr.properties hp .mixed hc.a
  have hK := hr.properties hp .center hc.k
  have hs (n : ℕ) : ∃ P Q, Schur h (X n).D (X n).A (X n).K P Q :=
    Residual.projected_schur (X n).Y (by omega)
  choose Pm Qm hM using hs
  obtain ⟨P,Q,Qm',s,hq,hrank⟩ := Residual.limit_schur (Eventually.of_forall hM)
    hc.d hc.a hc.k hD.1.hs.compact
  have hsign := signs hr hp hc
  have hpos := Residual.schur_pos s
  obtain ⟨hb,hb'⟩ := (center_upper hsign).tr_le hpos
  have hsym : star D = D := by
    have ht : star (1-D) = 1-D := s.pos.isSelfAdjoint.star_eq
    rwa [star_sub,star_one,sub_right_inj] at ht
  have ha : Admissible h c D A K :=
    ⟨hD.1,hA.1,hK.1,hsym,hpos.isSelfAdjoint.star_eq,⟨P,Q,s⟩,hsign⟩
  refine ⟨ha,hD.2,hA.2,hK.2,?_,?_,hb,hb'⟩
  · refine strong_of_trace (C := allowance (c+1)) hc.k hpos hb ?_
    filter_upwards [hr.accounting hp] with n hn
    have ht := (X n).pos_trace
    exact ⟨lift_pos (Blocks.K_psd (X n).Y),ht.1,ht.2.trans hn.2⟩
  · refine trace_loss (L := 2*c+2) s hq hrank hc.a hc.k hA.1.hs hA.2 ?_
    filter_upwards [hr.hs_bound hp .mixed,hr.hs_bound hp .diff] with n hn hd
    exact ⟨hn.1,hn.2,hd⟩

theorem limit (hh : 1 ≤ h) (hk : k = 2*h-1 ∨ k = 2*h) (hr : Regime X c) :
    ∃ (φ : ℕ → ℕ) (p : ∀ n, Equiv.Perm (Fin (X (φ n)).m)) (D A K : Op),
      StrictMono φ ∧ Converges (subsequence X φ p) D A K ∧
        Conclusion (subsequence X φ p) h c D A K := by
  obtain ⟨φ,p,D,A,K,hφ,hc⟩ := compact hr (by omega)
  exact ⟨φ,p,D,A,K,hφ,hc,forward hh hk (hr.subseq hφ p) hc⟩

end SC.Limit
