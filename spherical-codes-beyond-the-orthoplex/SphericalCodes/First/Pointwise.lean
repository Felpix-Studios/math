import SphericalCodes.First.Defect
import SphericalCodes.Kernel.Integral

/-! # The trace defect as an integral on the unit square -/
noncomputable section
namespace SC.First
open SC.Kernel MeasureTheory Filter
open scoped RealInnerProductSpace
variable {V : Op} {u h : Square}

/-- Both kernels exist and are unique as elements of L². -/
theorem Parameter.kernels (p : Parameter V) :
    (∃! u : Square, Represents V u) ∧ (∃! h : Square, Represents (correction V) h) :=
  ⟨p.bounded.hs.represents,(correction_bounded p.bounded p.sym).hs.represents⟩

lemma cap_iff_ae (hu : Represents V u) (hh : Represents (correction V) h) :
    (Upper (correction V + V) 2 ∧ Upper (correction V - V) 2) ↔
      ∀ᵐ z ∂μ.prod μ, h z + |u z| ≤ 2 := by
  rw [(hh.add hu).upper_ae,(hh.sub hu).upper_ae,← eventually_and]
  apply eventually_congr
  filter_upwards [Lp.coeFn_add h u,Lp.coeFn_sub h u] with z ha hs
  rw [ha,hs,Pi.add_apply,Pi.sub_apply]
  conv_rhs => rw [← le_sub_iff_add_le',abs_le]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]

theorem Parameter.cap_ae (p : Parameter V) (hu : Represents V u) (hh : Represents (correction V) h) :
    ∀ᵐ z ∂μ.prod μ, h z + |u z| ≤ 2 :=
  (cap_iff_ae hu hh).mp ⟨p.upper,p.lower⟩

private lemma room_ae (h : Square) :
    ∀ᵐ z ∂μ.prod μ, ((2:ℝ) • tensor one one - h : Square) z = 2 - h z := by
  rw [tensor_one]
  filter_upwards [Lp.coeFn_sub ((2:ℝ) • Lp.const 2 (μ.prod μ) (1:ℝ)) h,
    Lp.coeFn_smul (2:ℝ) (Lp.const 2 (μ.prod μ) (1:ℝ)),
    Lp.coeFn_const 2 (μ.prod μ) (1:ℝ)] with z ha hs hc
  simp only [ha,Pi.sub_apply,hs,Pi.smul_apply,smul_eq_mul,hc,Function.const_apply,mul_one]

private lemma room_integrable (h : Square) :
    Integrable (fun z => (2 - h z)^2) (μ.prod μ) := by
  refine (Lp.memLp ((2:ℝ) • tensor one one - h)).integrable_sq.congr ?_
  exact (room_ae h).mono fun _ he => congrArg (· ^ 2) he

/-- The integral identity in Section 7.2. -/
theorem trace_defect_integral (p : Parameter V) (hu : Represents V u)
    (hh : Represents (correction V) h) :
    4 * (1 - tr (center V)) = ∫ z, (2 - h z)^2 - (u z)^2 ∂μ.prod μ := by
  have hr : Represents (room V) ((2:ℝ) • tensor one one - h) :=
    ((represents_tensor one one).smul 2).sub hh
  rw [(trace_defect p).1,hr.hsSq_eq,hu.hsSq_eq,integral_sub (room_integrable h)
    (Lp.memLp u).integrable_sq,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  simp only [L2.inner_def,Real.inner_apply,← sq]
  exact congrArg (· - ∫ z, (u z)^2 ∂μ.prod μ)
    (integral_congr_ae ((room_ae h).mono fun _ he => congrArg (· ^ 2) he))

/-- The integrated defect vanishes precisely when the cap is saturated
almost everywhere. -/
theorem trace_one_ae (p : Parameter V) (hu : Represents V u) (hh : Represents (correction V) h) :
    tr (center V) = 1 ↔ ∀ᵐ z ∂μ.prod μ, h z + |u z| = 2 := by
  let f := fun z => (2 - h z)^2 - (u z)^2
  have hf : Integrable f (μ.prod μ) := (room_integrable h).sub (Lp.memLp u).integrable_sq
  have hcap : ∀ᵐ z ∂μ.prod μ, |u z| ≤ 2 - h z :=
    (p.cap_ae hu hh).mono fun _ hz => le_sub_iff_add_le'.mpr hz
  have hn : 0 ≤ᵐ[μ.prod μ] f := by
    filter_upwards [hcap] with z hz
    change 0 ≤ (2 - h z)^2 - (u z)^2
    rw [sub_nonneg,← sq_abs (u z)]
    exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  have he : tr (center V) = 1 ↔ (∫ z, f z ∂μ.prod μ) = 0 := by
    rw [show (∫ z, f z ∂μ.prod μ) = _ from (trace_defect_integral p hu hh).symm]
    constructor <;> intro ha <;> linarith only [ha]
  rw [he,integral_eq_zero_iff_of_nonneg_ae hn hf]
  apply eventually_congr
  filter_upwards [hcap] with z hz
  change (2 - h z)^2 - (u z)^2 = 0 ↔ _
  rw [sub_eq_zero,← sq_abs (u z),sq_eq_sq₀ ((abs_nonneg _).trans hz) (abs_nonneg _)]
  constructor <;> intro ha <;> linarith only [ha]

end SC.First
