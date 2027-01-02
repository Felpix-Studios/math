import SphericalCodes.Trace.Finite
import SphericalCodes.Trace.Strong
import SphericalCodes.Trace.Weak
import SphericalCodes.Residual.Transfer

/-!
# Trace loss

Subtracting the squared Hilbert–Schmidt norm of the off-diagonal block
leaves a finite-rank trace and a mixed pairing. A uniform rank bound gives
continuity of the first term. In the second, one factor converges weakly
and the correction containing the cutoff inverse converges strongly.
-/

noncomputable section
namespace SC.Kernel
open ContinuousLinearMap Filter
open scoped RealInnerProductSpace Topology

variable {h : ℕ} {A B D K P Q : Op} {Am Bm Dm Km Qm : ℕ → Op} {L : ℝ}

theorem trace_split (ha : HS A) (hk : K.IsPositive)
    (hf : (K - A * Q * star A).IsPositive) (hfin : FinRank (K - A * Q * star A)) :
    tr K - hsSq A = tr (K - A * Q * star A) + pairing (A * (Q - 1)) A := by
  have ht : Tendsto (fun n => ∑ i, ⟪e n i,K (e n i)⟫) atTop
      (𝓝 (tr (K - A * Q * star A) + pairing (A * Q) A)) := by
    refine ((tr_tendsto hf hfin.tr_bdd).add (pairing_tendsto (ha.mul_right Q) ha)).congr
      fun n => ?_
    simp only [sub_apply,inner_sub_right,inner_star_mul,Finset.sum_sub_distrib,sub_add_cancel]
  have hb := (tr_bdd hk ((ht.eventually_lt_const (lt_add_one _)).mono fun _ hn => hn.le)).1
  rw [tendsto_nhds_unique (tr_tendsto hk hb) ht, mul_sub, mul_one,
    pairing_sub (ha.mul_right Q) ha ha, pairing_self ha, add_sub_assoc]

theorem weak_strong_pairing (hw : Weak Am A) (hB : HS B) (hstrong : Strong Bm B)
    (hb : ∀ᶠ n in atTop, HS (Am n) ∧ hs (Am n) ≤ L ∧ HS (Bm n)) :
    Tendsto (fun n => pairing (Bm n) (Am n)) atTop (𝓝 (pairing B A)) := by
  have ht : Tendsto (fun n => hs (Bm n - B) * L) atTop (𝓝 0) := by
    simpa only [zero_mul] using (show Tendsto _ _ _ from hstrong).mul_const L
  have h₀ : Tendsto (fun n => pairing (Bm n) (Am n) - pairing B (Am n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
    filter_upwards [hb] with n hn
    rw [Real.norm_eq_abs, ← pairing_sub hn.2.2 hB hn.1]
    exact (pairing_le (hn.2.2.sub hB) hn.1).trans
      (mul_le_mul_of_nonneg_left hn.2.1 (hs_nonneg _))
  have h₁ : Tendsto (fun n => pairing B (Am n)) atTop (𝓝 (pairing B A)) := by
    simpa only [pairing_comm B] using hw B hB
  simpa only [sub_add_cancel,zero_add] using h₀.add h₁

private theorem cutoff_bound (hp : FinRank P) (hq : Tendsto Qm atTop (𝓝 Q))
    (he : ∀ᶠ n in atTop, Qm n - 1 = Qm n * Dm n * (1-P) - P)
    (hd : ∀ᶠ n in atTop, HS (Dm n) ∧ hs (Dm n) ≤ L) :
    ∃ M : ℝ, ∀ᶠ n in atTop, HS (Qm n - 1) ∧ hs (Qm n - 1) ≤ M := by
  refine ⟨(‖Q‖ + 1) * L * ‖1 - P‖ + hs P, ?_⟩
  filter_upwards [he,hd,hq.norm.eventually_lt_const (lt_add_one _)] with n hn dn qn
  have ht := dn.1.mul_left (Qm n)
  rw [hn]
  refine ⟨(ht.mul_right _).sub hp.hs, (hs_sub_le (ht.mul_right _) hp.hs).trans ?_⟩
  refine add_le_add_left ((hs_mul_le_right ht _).trans ?_) _
  refine mul_le_mul_of_nonneg_right ((hs_mul_le_left _ dn.1).trans ?_) (norm_nonneg _)
  exact mul_le_mul qn.le dn.2 (hs_nonneg _) (by positivity)

private theorem strong_correction (hA : HS A) (ha : Tendsto Am atTop (𝓝 A))
    (hq : Tendsto Qm atTop (𝓝 Q)) {M : ℝ}
    (hb : ∀ᶠ n in atTop, HS (Qm n - 1) ∧ hs (Qm n - 1) ≤ M) :
    Strong (fun n => Am n * (Qm n - 1)) (A * (Q - 1)) := by
  have hu := ((tendsto_iff_norm_sub_tendsto_zero.mp ha).mul_const M).add
    ((tendsto_iff_norm_sub_tendsto_zero.mp hq).const_mul (hs A))
  rw [zero_mul,mul_zero,add_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun _ => hs_nonneg _) ?_ hu
  filter_upwards [hb] with n hn
  have he : Am n * (Qm n - 1) - A * (Q - 1) =
      (Am n - A) * (Qm n - 1) + A * (Qm n - Q) := by
    rw [sub_mul,mul_sub A,mul_sub A,mul_sub A]
    abel
  rw [he]
  refine (hs_add_le (hn.1.mul_left _) (hA.mul_right _)).trans ?_
  exact add_le_add ((hs_mul_le_left _ hn.1).trans
    (mul_le_mul_of_nonneg_left hn.2 (norm_nonneg _))) (hs_mul_le_right hA _)

/-- Trace loss for the cutoff inverses obtained in the residual rank argument. -/
theorem trace_loss (s : Schur h D A K P Q) (hq : Tendsto Qm atTop (𝓝 Q))
    (hr : ∀ᶠ n in atTop,
      (Qm n).IsPositive ∧ Qm n - 1 = Qm n * Dm n * (1-P) - P ∧
      (Km n - Am n * Qm n * star (Am n)).IsPositive ∧
      FinRank (Km n - Am n * Qm n * star (Am n)) ∧
      rank (Km n - Am n * Qm n * star (Am n)) ≤ rank P - h)
    (ha : Tendsto Am atTop (𝓝 A)) (hk : Tendsto Km atTop (𝓝 K))
    (hA : HS A) (hw : Weak Am A)
    (hb : ∀ᶠ n in atTop, HS (Am n) ∧ hs (Am n) ≤ L ∧ HS (Dm n) ∧ hs (Dm n) ≤ L) :
    Tendsto (fun n => tr (Km n) - hsSq (Am n - A)) atTop (𝓝 (tr K)) := by
  have hf := tr_tendsto_of_rank (hk.sub ((ha.mul hq).mul ha.star)) s.ffin
    (hr.mono fun _ hn => hn.2.2.2)
  obtain ⟨M,hm⟩ := cutoff_bound s.pfin hq (hr.mono fun _ hn => hn.2.1)
    (hb.mono fun _ hn => hn.2.2)
  have hc := strong_correction hA ha hq hm
  have hp := weak_strong_pairing (L := L) hw (hA.mul_right _) hc
    (hb.mono fun _ hn => ⟨hn.1,hn.2.1,hn.1.mul_right _⟩)
  have ht : Tendsto (fun n => tr (Km n) - hsSq (Am n)) atTop (𝓝 (tr K - hsSq A)) := by
    rw [trace_split hA (SC.Residual.schur_pos s) s.residual s.ffin]
    refine (hf.add hp).congr' ?_
    filter_upwards [hr,hb] with n hn bn
    have hkn : (Km n).IsPositive := by
      have hu : (Am n * Qm n * star (Am n)).IsPositive := hn.1.conj_adjoint (Am n)
      simpa only [sub_add_cancel] using hn.2.2.1.add hu
    exact (trace_split bn.1 hkn hn.2.2.1 hn.2.2.2.1).symm
  have hx := (ht.add ((hw A hA).const_mul 2)).sub_const (hsSq A)
  rw [pairing_self hA, show tr K - hsSq A + 2 * hsSq A - hsSq A = tr K by ring] at hx
  refine hx.congr fun n => ?_
  simp only [pairing]
  ring

end SC.Kernel
