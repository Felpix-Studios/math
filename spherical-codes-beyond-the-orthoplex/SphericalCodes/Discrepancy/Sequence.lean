import SphericalCodes.Discrepancy.Projection

/-!
# Choosing arbitrarily large exact orders

Taking orders 5^(n+2) keeps every dimension at least sixteen. The
finite identities give separate limits for the two norms of the
mixed block without any choice of ordering of the field.
-/

noncomputable section
open scoped Topology RealInnerProductSpace
open Filter SC.Kernel SC.Limit
namespace SC.Discrepancy

structure Witness (m : ℕ) (Z : Sample 2) : Prop where
  large : 16 ≤ Z.d
  order : m = Z.d+1
  ceiling : Z.s = cost m
  attained : ∃ i j, i ≠ j ∧ ⟪Z.x i,Z.x j⟫ = Z.s
  diff : ‖Z.D - J‖ = |cost m - factor m|
  mixed : ‖Z.A‖^2 = factor m ^ 2 * m
  cent : ‖Z.K‖ = factor m
  mixed_hs : hsSq Z.A = factor m ^ 2 * m * ((m:ℝ)-1)
  trace : tr Z.K = weight m

lemma witness (m : ℕ) (hm : 16 < m) (hp : IsPrimePow m) (hr : m % 4 = 1) :
    ∃ Z : Sample 2, Witness m Z := by
  have h₁ : 1 < m := by omega
  obtain ⟨E,he⟩ := character_exists hp hr
  obtain ⟨Z,hd,hs,_,_,hD,hA,hK,ht⟩ := he.sample (d := m-1) (by omega) (by omega)
  refine ⟨Z,by omega,by omega,hs,ht,?_,?_,?_,?_,?_⟩
  · rw [hD,difference_eq (by omega),norm_smul,proj_norm h₁,mul_one,Real.norm_eq_abs]
  · rw [hA,he.cross_norm h₁]
  · rw [hK,center,lift_smul,norm_smul,proj_norm h₁,mul_one,
      Real.norm_of_nonneg (factor_nonneg h₁)]
  · rw [hA,he.cross_hs h₁]
  · rw [hK,center_trace h₁]

def order (n : ℕ) := 5^(n+2)

lemma order_witness (n : ℕ) : ∃ Z : Sample 2, Witness (order n) Z := by
  apply witness
  · exact lt_of_lt_of_le (by decide : 16 < 5^2)
      (Nat.pow_le_pow_right (by decide) (by omega))
  · exact (show Nat.Prime 5 by decide).isPrimePow.pow (by omega)
  · unfold order
    rw [Nat.pow_mod]
    norm_num

lemma order_top : Tendsto order atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (5:ℕ))).comp
    (tendsto_atTop_mono (fun n => Nat.le_add_right n 2) tendsto_id)

variable {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)

include hm in
lemma factors :
    Tendsto (fun n => cost (m n)) atTop (𝓝 0) ∧
    Tendsto (fun n => weight (m n)) atTop (𝓝 1) ∧
    Tendsto (fun n => factor (m n)) atTop (𝓝 0) ∧
    Tendsto (fun n => factor (m n)^2 * m n) atTop (𝓝 0) ∧
    Tendsto (fun n => factor (m n)^2 * m n * ((m n:ℝ)-1)) atTop (𝓝 1) := by
  have ht : Tendsto (fun n => (m n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hu : Tendsto (fun n => (m n:ℝ)-1) atTop atTop := by
    simpa only [sub_eq_add_neg] using ht.atTop_add (tendsto_const_nhds (x := (-1:ℝ)))
  have hc : Tendsto (fun n => cost (m n)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1:ℝ))).div_atTop (ht.atTop_add tendsto_const_nhds)
  have hw : Tendsto (fun n => weight (m n)) atTop (𝓝 1) := by
    simp only [weight_eq]
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hc
  have hf : Tendsto (fun n => factor (m n)) atTop (𝓝 0) := hw.div_atTop hu
  have hfm : Tendsto (fun n => factor (m n) * m n) atTop (𝓝 1) := by
    have h := hw.add hf
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [hu.eventually (eventually_gt_atTop 0)] with n hn
    dsimp only [factor]
    field_simp
    ring
  refine ⟨hc,hw,hf,?_,?_⟩
  · simpa only [sq,mul_assoc,zero_mul] using hf.mul hfm
  · have h := hfm.mul hw
    rw [one_mul] at h
    refine h.congr' ?_
    filter_upwards [hu.eventually (eventually_gt_atTop 0)] with n hn
    dsimp only [factor]
    field_simp

variable {X : ℕ → Sample 2} (hx : ∀ n, Witness (m n) (X n))

include hm hx in
theorem limits : Regime X 1 ∧ Converges X J 0 0 ∧
    Tendsto (fun n => hsSq (X n).A) atTop (𝓝 1) ∧
    Tendsto (fun n => tr (X n).K) atTop (𝓝 1) := by
  obtain ⟨hc,hw,hf,ha,ht⟩ := factors hm
  have hd : Tendsto (fun n => (X n).d) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [hm.eventually (eventually_ge_atTop (b+1))] with n hn
    rw [(hx n).order] at hn
    omega
  have hsc : Tendsto (fun n => (X n).d * (X n).s) atTop (𝓝 1) := by
    have h := hw.sub hc
    rw [sub_zero] at h
    refine h.congr fun n => ?_
    rw [(hx n).ceiling,(hx n).order,weight,cost,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  refine ⟨⟨hd,hsc⟩,⟨?_,?_,?_⟩,ht.congr (fun n => (hx n).mixed_hs.symm),
    hw.congr (fun n => (hx n).trace.symm)⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    simp_rw [fun n => (hx n).diff]
    simpa using (hc.sub hf).abs
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    have hh := ha.sqrt
    simp_rw [← fun n => (hx n).mixed,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] at hh
    exact hh
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [sub_zero,fun n => (hx n).cent] using hf

end SC.Discrepancy
