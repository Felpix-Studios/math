import SphericalCodes.Trace.Basic
import SphericalCodes.Kernel.Trace

/-! # Normalization, the diagonal error and the second-order gap -/

noncomputable section
namespace SC.Sharpness
open Filter Kernel
open scoped Topology

variable {d m : ℕ → ℕ} {t : ℝ} {R : ℕ → ℝ}

private lemma ratio (hd : Tendsto d atTop atTop) (a b : ℝ) (hb : 0 ≤ b) :
    Tendsto (fun n => ((d n:ℝ) + a) / (d n + b)) atTop (𝓝 1) := by
  have he : Tendsto (fun n => (d n : ℝ) + b) atTop atTop := by
    apply tendsto_atTop.mpr
    intro x
    filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).comp hd).eventually
      (eventually_ge_atTop (x-b))] with n hn
    exact sub_le_iff_le_add.mp hn
  have ht := (he.const_div_atTop (a - b)).const_add 1
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hd.eventually (eventually_gt_atTop 0)] with n hn
  field_simp
  ring

lemma normalization (hd : Tendsto d atTop atTop) (ht : 0 ≤ t) :
    Tendsto (fun n => ((d n : ℝ) + 1) / (d n + 2*t)) atTop (𝓝 1) ∧
    Tendsto (fun n => (d n:ℝ) * (1 / (d n + 2*t))) atTop (𝓝 1) ∧
    Tendsto (fun n => ((d n : ℝ) + 1) * d n *
      (1 / (d n + 2*t) - 1 / ((d n:ℝ) + 2))) atTop (𝓝 (2*(1-t))) := by
  have hr := ratio hd 1 (2*t) (by positivity)
  refine ⟨hr,?_,?_⟩
  · simpa only [add_zero,← mul_div_assoc,mul_one] using ratio hd 0 (2*t) (by positivity)
  have hx := (hr.mul (ratio hd 0 2 (by norm_num))).mul_const (2*(1-t))
  rw [one_mul,one_mul] at hx
  refine hx.congr' ?_
  filter_upwards [hd.eventually (eventually_gt_atTop 0)] with n hn
  field_simp
  ring

lemma scalar_strong {A : Op} (ha : HS A) (hr : Tendsto R atTop (𝓝 1)) :
    Strong (fun n => R n • A) A := by
  have ht := ((hr.sub_const 1).abs).mul_const (hs A)
  rw [sub_self,abs_zero,zero_mul] at ht
  refine squeeze_zero (fun n => hs_nonneg _) (fun n => ?_) ht
  simpa only [sub_smul,one_smul] using hs_smul_le ha (R n - 1)

private lemma hs_P (m : ℕ) : HS (P m) ∧ hs (P m) = Real.sqrt m := by
  rw [← lift_one]
  refine ⟨(lift_fin _).hs,?_⟩
  rw [hs,hsSq_lift]
  simp [Matrix.one_apply]

lemma defect_strong {A : Op} (ha : HS A) (hd : Tendsto d atTop atTop)
    (hm : ∀ n, m n = d n + 1) (ht : 0 ≤ t) (hr : ∀ n, R n = (m n : ℝ) / (d n + 2*t)) :
    Strong (fun n => (1 - R n) • P (m n) + R n • A) A := by
  have hR : Tendsto R atTop (𝓝 1) := by
    simpa only [funext hr,hm,Nat.cast_add,Nat.cast_one] using (normalization hd ht).1
  have hM : Tendsto m atTop atTop := tendsto_atTop.mpr fun b =>
    (hd.eventually (eventually_ge_atTop b)).mono fun n hn => hn.trans (by rw [hm];omega)
  have hsq := Real.tendsto_sqrt_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hM)
  have hz : Tendsto (fun n => |1 - R n| * hs (P (m n))) atTop (𝓝 0) := by
    have he := ((hsq.const_div_atTop (2*t-1)).mul hR).abs
    rw [zero_mul,abs_zero] at he
    refine he.congr' ?_
    filter_upwards [hd.eventually (eventually_gt_atTop 0)] with n hn
    dsimp only [Function.comp_apply]
    rw [(hs_P _).2]
    conv_rhs => rhs; rw [← abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [← abs_mul]
    congr 1
    rw [hr,hm,Nat.cast_add,Nat.cast_one]
    field_simp
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hb := hz.add (scalar_strong ha hR)
  rw [add_zero] at hb
  refine squeeze_zero (fun n => hs_nonneg _) (fun n => ?_) hb
  rw [add_sub_assoc]
  refine (hs_add_le ((hs_P _).1.smul _) ((ha.smul _).sub ha)).trans ?_
  exact add_le_add_left (hs_smul_le (hs_P _).1 _) _

end SC.Sharpness
