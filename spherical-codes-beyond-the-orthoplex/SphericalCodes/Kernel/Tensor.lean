import SphericalCodes.Kernel.Defs

/-!
# Products of functions on the interval

Products of nonnegative tests detect the almost-everywhere order on the
square. Fubini gives a row inequality for each test in the second variable.
A countable dense subset of the positive cone gives one common exceptional
null set, after which continuity permits every nonnegative test.
-/

noncomputable section
namespace SC.Kernel
open MeasureTheory Filter TopologicalSpace
open scoped RealInnerProductSpace

abbrev Square := Lp ℝ 2 (μ.prod μ)

lemma memLp_tensor (f g : H) : MemLp (fun z : ℝ × ℝ => f z.1 * g z.2) 2 (μ.prod μ) := by
  apply (memLp_two_iff_integrable_sq
    (((Lp.memLp f).comp_fst μ).1.mul ((Lp.memLp g).comp_snd μ).1)).mpr
  simp only [Pi.mul_apply,mul_pow]
  exact (Lp.memLp f).integrable_sq.mul_prod (Lp.memLp g).integrable_sq

def tensor (f g : H) : Square := (memLp_tensor f g).toLp _

theorem tensor_ae (f g : H) : ∀ᵐ z ∂μ.prod μ, tensor f g z = f z.1 * g z.2 :=
  (memLp_tensor f g).coeFn_toLp

theorem tensor_inner (f g x y : H) :
    ⟪tensor f g,tensor x y⟫ = ⟪f,x⟫ * ⟪g,y⟫ := by
  simp only [L2.inner_def,Real.inner_apply]
  rw [← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [tensor_ae f g,tensor_ae x y] with z hz hz'
  rw [hz,hz']
  ring

private lemma coe_nonneg {f : H} (hf : 0 ≤ f) : ∀ᵐ x ∂μ, 0 ≤ f x := by
  filter_upwards [(Lp.coeFn_le _ _).mpr hf,Lp.coeFn_zero ℝ 2 μ] with x hx h0
  rwa [h0,Pi.zero_apply] at hx

theorem tensor_nonneg {f g : H} (hf : 0 ≤ f) (hg : 0 ≤ g) : 0 ≤ tensor f g := by
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [tensor_ae f g,Lp.coeFn_zero ℝ 2 (μ.prod μ),
    Measure.quasiMeasurePreserving_fst.ae (coe_nonneg hf),
    Measure.quasiMeasurePreserving_snd.ae (coe_nonneg hg)] with z hz h0 hx hy
  rw [h0,Pi.zero_apply,hz]
  exact mul_nonneg hx hy

theorem tensor_integral (f g : H) (u : Square) :
    ⟪tensor f g,u⟫ = ∫ x, f x * (∫ y, g y * u (x,y) ∂μ) ∂μ := by
  simp only [L2.inner_def,Real.inner_apply]
  calc
    _ = ∫ z, (f z.1 * g z.2) * u z ∂μ.prod μ := by
      apply integral_congr_ae
      filter_upwards [tensor_ae f g] with z hz
      rw [hz]
    _ = _ := by
      rw [integral_prod (fun z : ℝ × ℝ => f z.1 * g z.2 * u z) ((memLp_tensor f g).integrable_mul (Lp.memLp u))]
      simp only [mul_assoc, integral_const_mul]

private lemma ae_le_of_tests {u v : ℝ → ℝ} (hu : Integrable u μ) (hv : Integrable v μ)
    (h : ∀ f : H, 0 ≤ f → (∫ x, f x * u x ∂μ) ≤ ∫ x, f x * v x ∂μ) :
    u ≤ᵐ[μ] v := by
  apply ae_le_of_forall_setIntegral_le hu hv
  intro s hs hμs
  let f : H := indicatorConstLp 2 hs hμs.ne (1:ℝ)
  have he : ∀ᵐ x ∂μ, f x = s.indicator (fun _ => (1:ℝ)) x := indicatorConstLp_coeFn
  have hf : 0 ≤ f := by
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [he,Lp.coeFn_zero ℝ 2 μ] with x hx h0
    rw [h0,Pi.zero_apply,hx]
    by_cases hxs : x ∈ s <;> simp [hxs]
  have hi (w : ℝ → ℝ) : (∫ x, f x * w x ∂μ) = ∫ x in s, w x ∂μ := by
    rw [← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    by_cases hxs : x ∈ s <;> simp [hx,hxs]
  rw [← hi, ← hi]
  exact h f hf

lemma memLp_row (u : Square) : ∀ᵐ x ∂μ, MemLp (fun y => u (x,y)) 2 μ := by
  filter_upwards [(Lp.memLp u).integrable_sq.prod_right_ae] with x hx
  have hm : StronglyMeasurable (fun y => u (x,y)) :=
    (Lp.stronglyMeasurable u).comp_measurable (measurable_const.prodMk measurable_id)
  exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hx

private lemma row_integrable (u : Square) (g : H) :
    Integrable (fun x => ∫ y, g y * u (x,y) ∂μ) μ :=
  (((Lp.memLp g).comp_snd μ).integrable_mul (Lp.memLp u)).integral_prod_left

private lemma row_inner {w : ℝ → ℝ} (hw : MemLp w 2 μ) (g : H) :
    (∫ y, g y * w y ∂μ) = ⟪g,hw.toLp w⟫ := by
  simp only [L2.inner_def,Real.inner_apply]
  apply integral_congr_ae
  filter_upwards [hw.coeFn_toLp] with y hy
  rw [hy]

theorem tensor_le {u v : Square}
    (h : ∀ f g : H, 0 ≤ f → 0 ≤ g → ⟪tensor f g,u⟫ ≤ ⟪tensor f g,v⟫) : u ≤ v := by
  let _ : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let C := {g : H // 0 ≤ g}
  let _ : Nonempty C := ⟨⟨0,le_rfl⟩⟩
  have htest (g : C) :
      ∀ᵐ x ∂μ, (∫ y, g.val y * u (x,y) ∂μ) ≤ ∫ y, g.val y * v (x,y) ∂μ := by
    apply ae_le_of_tests (row_integrable u g.val) (row_integrable v g.val)
    intro f hf
    rw [← tensor_integral,← tensor_integral]
    exact h _ _ hf g.property
  have hd := ae_all_iff.mpr fun n => htest (denseSeq C n)
  apply (Lp.coeFn_le _ _).mp
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_le (Lp.stronglyMeasurable u).measurable
      (Lp.stronglyMeasurable v).measurable)).mpr
  filter_upwards [hd,memLp_row u,memLp_row v] with x hx hu hv
  refine ae_le_of_tests (hu.integrable (by norm_num)) (hv.integrable (by norm_num)) ?_
  intro f hf
  rw [row_inner hu,row_inner hv]
  refine (denseRange_denseSeq C).induction_on
    (p := fun g => ⟪g.val,hu.toLp _⟫ ≤ ⟪g.val,hv.toLp _⟫) ⟨f,hf⟩ ?_ ?_
  · exact isClosed_le (continuous_subtype_val.inner continuous_const)
      (continuous_subtype_val.inner continuous_const)
  · intro n
    rw [← row_inner, ← row_inner]
    exact hx n

theorem tensor_ext {u v : Square}
    (h : ∀ f g : H, ⟪tensor f g,u⟫ = ⟪tensor f g,v⟫) : u = v :=
  le_antisymm (tensor_le fun f g _ _ => (h f g).le)
    (tensor_le fun f g _ _ => (h f g).ge)

end SC.Kernel
