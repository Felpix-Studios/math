import SphericalCodes.First.Reciprocal
import SphericalCodes.Kernel.Integral

/-! # Measurable signs and their action on integral kernels -/

noncomputable section
namespace SC.Interval
open Kernel First MeasureTheory Filter
open scoped RealInnerProductSpace

lemma sign_representative (u : First.Sign) :
    ∃ ε : ℝ → ℝ, Measurable ε ∧ (∀ x, |ε x| = 1) ∧ ⇑u.val =ᵐ[μ] ε := by
  have h := (Lp.stronglyMeasurable u.val).measurable
  refine ⟨fun x => if |u.val x| = 1 then u.val x else 1,
    Measurable.ite (measurableSet_eq_fun h.abs measurable_const) h measurable_const,?_,?_⟩
  · intro x
    by_cases hx : |u.val x| = 1 <;> simp [hx]
  · exact u.unit_ae.mono fun x hx => (if_pos hx).symm

lemma sign_of_measurable {ε : ℝ → ℝ} (he : Measurable ε) (hu : ∀ x, |ε x| = 1) :
    ∃ u : First.Sign, ⇑u.val =ᵐ[μ] ε := by
  have hm : MemLp ε 2 μ := by
    apply (memLp_const (1:ℝ)).mono he.aestronglyMeasurable
    exact Eventually.of_forall fun x => by simp [Real.norm_eq_abs,hu]
  refine ⟨⟨hm.toLp ε,?_⟩,hm.coeFn_toLp⟩
  apply Lp.ext
  filter_upwards [Lp.coeFn_abs (hm.toLp ε),hm.coeFn_toLp,Lp.coeFn_const 2 μ (1:ℝ)]
    with x ha hb hc
  exact ha.trans (by rw [hb,hu]; exact hc.symm)

/-- Independent sign multipliers on the output and input act on the
first and second coordinates of the kernel. -/
private lemma multiply_iff {B C : Op} {b c : Square} (u w : First.Sign)
    (hb : Represents B b) (hc : Represents C c) :
    u.op * B * w.op = C ↔ ∀ᵐ z ∂μ.prod μ, u.val z.1 * b z * w.val z.2 = c z := by
  let f := fun z : ℝ × ℝ => u.val z.1 * b z * w.val z.2
  have hf : MemLp f 2 (μ.prod μ) := by
    apply (Lp.memLp b).mono ((((Lp.memLp u.val).comp_fst μ).1.mul (Lp.memLp b).1).mul
      ((Lp.memLp w.val).comp_snd μ).1)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae u.unit_ae,
      Measure.quasiMeasurePreserving_snd.ae w.unit_ae] with z hz hw
    simp [Real.norm_eq_abs,hz,hw]
  have hr : Represents (u.op * B * w.op) (hf.toLp f) := by
    intro x y
    rw [op_apply,op_apply,← u.op_move,hb]
    simp only [L2.inner_def,Real.inner_apply]
    apply integral_congr_ae
    filter_upwards [tensor_ae (u.op x) (w.op y),tensor_ae x y,hf.coeFn_toLp,
      Measure.quasiMeasurePreserving_fst.ae (u.coe_op x),
      Measure.quasiMeasurePreserving_snd.ae (w.coe_op y)] with z ha hb hc hx hy
    rw [ha,hb,hc,hx,hy]
    unfold f
    ring
  constructor
  · intro he
    rw [he] at hr
    have ha := hf.coeFn_toLp
    rw [hr.unique hc] at ha
    exact ha.symm
  · intro he
    have hh : hf.toLp f = c := Lp.ext (hf.coeFn_toLp.trans he)
    rw [hh] at hr
    exact hr.unique_op hc

theorem orientation_iff {D A K V : Op} {d a k v : Square} {ε : ℝ → ℝ}
    {u : First.Sign} (he : ⇑u.val =ᵐ[μ] ε) (hd : Represents D d) (ha : Represents A a)
    (hk : Represents K k) (hv : Represents V v) :
    u.conj D = J-K ∧ A * u.op = mixed V ↔
      ∀ᵐ z ∂μ.prod μ, ε z.1 * d z * ε z.2 = 1 - k z ∧ a z * ε z.2 = -v z / 2 := by
  have h₁ := multiply_iff u u hd ((represents_tensor one one).sub hk)
  have h₂ := multiply_iff First.Sign.trivial u ha (hv.smul (-1/2))
  rw [First.Sign.trivial_op,one_mul] at h₂
  rw [First.Sign.conj,J,mixed,h₁,h₂,← eventually_and]
  apply eventually_congr
  rw [tensor_one]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
    Measure.quasiMeasurePreserving_snd.ae he,
    Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_const 2 μ (1:ℝ)),
    Lp.coeFn_sub (Lp.const 2 (μ.prod μ) (1:ℝ)) k,Lp.coeFn_const 2 (μ.prod μ) (1:ℝ),
    Lp.coeFn_smul (-1/2:ℝ) v] with z hx hy ho hs hc hv'
  rw [hx,hy,show First.Sign.trivial.val z.1 = 1 from ho,one_mul,
    hs,Pi.sub_apply,hc,hv',Pi.smul_apply,smul_eq_mul,show -1/2*v z = -v z/2 by ring]
  rfl

end SC.Interval
