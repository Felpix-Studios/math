import SphericalCodes.First.Radial

/-! # Operator continuity and the path to the antipodal triple -/
noncomputable section
namespace SC.First
open SC.Kernel ContinuousLinearMap Filter
open scoped Topology
variable {X Y A B : Op}

lemma Root.norm_le (hx : Root A X) (hy : Root B Y) :
    ‖X-Y‖ ≤ ‖A-B‖ / 2 := by
  let a := ‖X‖ + ‖Y‖
  have ha : 0 ≤ a := by unfold a; positivity
  let Z := X-Y
  have hl := shifted_norm hx.pos (show ‖X‖ ≤ a from le_add_of_nonneg_right (norm_nonneg _))
  have hr := shifted_norm hy.pos (show ‖Y‖ ≤ a from le_add_of_nonneg_left (norm_nonneg _))
  have h : (a • (1:Op) - X) * Z + Z * (a • (1:Op) - Y) + (A-B) = (a+a+2) • Z := by
    rw [← hx.square,← hy.square,
      show X*X+X+X-(Y*Y+Y+Y) = X*Z + Z*Y + (Z+Z) by unfold Z; noncomm_ring,
      sub_mul,mul_sub Z (a • (1:Op)) Y,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
      add_smul (a+a) 2 Z,add_smul a a Z,two_smul]
    abel
  have hh := norm_add_le ((a • (1:Op) - X) * Z + Z * (a • (1:Op) - Y)) (A-B)
  rw [h,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < a+a+2)] at hh
  change ‖Z‖ ≤ _
  linarith only [hh,norm_add_le ((a • (1:Op) - X) * Z) (Z * (a • (1:Op) - Y)),
    norm_mul_le (a • (1:Op) - X) Z,norm_mul_le Z (a • (1:Op) - Y),
    mul_le_mul_of_nonneg_right hl (norm_nonneg Z),mul_le_mul_of_nonneg_left hr (norm_nonneg Z)]

lemma continuous_correction : Continuous correction := by
  refine continuous_iff_continuousAt.mpr fun X => ?_
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have ht : Continuous (fun A : Op => A * star A) := by fun_prop
  have he := (tendsto_iff_norm_sub_tendsto_zero.mp (ht.tendsto X)).div_const 2
  rw [zero_div] at he
  have h (A : Op) : Root (A * star A) (correction A) :=
    (root_exists (show (A * star A).IsPositive from isPositive_self_comp_adjoint A)).exists.choose_spec
  exact squeeze_zero (fun _ => norm_nonneg _) (fun Y => (h Y).norm_le (h X)) he

def path (V : Op) (z : ℝ) : Op × Op × Op :=
  (J-center (z • V),mixed (z • V),center (z • V))

theorem Parameter.path (p : Parameter A) :
    Continuous (SC.First.path A) ∧ SC.First.path A 0 = (J,0,0) ∧
    SC.First.path A 1 = (J-center A,mixed A,center A) ∧
    ∀ z ∈ Set.Icc (0:ℝ) 1, Admissible 1 1 (SC.First.path A z).1
      (SC.First.path A z).2.1 (SC.First.path A z).2.2 := by
  refine ⟨?_,?_,?_,fun z hz => (p.scale hz.1 hz.2).admissible⟩
  · unfold SC.First.path center mixed
    have hc : Continuous (fun z : ℝ => correction (z • A)) :=
      continuous_correction.comp (continuous_id.smul continuous_const)
    fun_prop
  · simp [SC.First.path,center,mixed,correction_zero]
  · simp [SC.First.path]

end SC.First
