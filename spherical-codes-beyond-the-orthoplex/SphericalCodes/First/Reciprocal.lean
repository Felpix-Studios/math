import SphericalCodes.First.Root
import SphericalCodes.First.Equality
import SphericalCodes.Trace.Basic

/-! # Parametrization by a single symmetric kernel -/
noncomputable section
namespace SC.First
open SC.Kernel ContinuousLinearMap
open scoped RealInnerProductSpace
variable {D A K V : Op}

/-- For symmetric V this is the positive square root of I+V² minus I. -/
def correction (V : Op) : Op :=
  (root_exists (show (V * star V).IsPositive from isPositive_self_comp_adjoint V)).exists.choose

lemma correction_root (h : star V = V) : Root (V*V) (correction V) := by
  have hp : Root (V * star V) (correction V) :=
    (root_exists (show (V * star V).IsPositive from isPositive_self_comp_adjoint V)).exists.choose_spec
  rwa [h] at hp

lemma correction_sym (h : star V = V) : star (correction V) = correction V :=
  (correction_root h).pos.isSelfAdjoint

lemma correction_comm (h : star V = V) : V * correction V = correction V * V :=
  (correction_root h).comm (mul_assoc _ _ _).symm

lemma correction_center (h : star V = V) (hc : V one = 0) : correction V one = 0 := by
  let X := correction V
  have hs : X*X+X+X = V*V := (correction_root h).square
  have hp : X.IsPositive := (correction_root h).pos
  have he : ⟪one,(X*X+X+X) one⟫ = 0 := by
    rw [hs,op_apply,hc,map_zero,inner_zero_right]
  have hx : ⟪one,(X*X) one⟫ = ‖X one‖^2 := by
    simpa only [hp.isSelfAdjoint.star_eq] using inner_mul_star_self X Kernel.one
  rw [add_apply,add_apply,inner_add_right,inner_add_right] at he
  exact norm_eq_zero.mp (by nlinarith only [he,hx,hp.inner_nonneg_right Kernel.one])

def center (V : Op) := (1/2:ℝ) • correction V
def mixed (V : Op) := (-1/2:ℝ) • V

structure Parameter (V : Op) : Prop where
  bounded : Bounded V
  sym : star V = V
  centered : V one = 0
  upper : Upper (correction V + V) 2
  lower : Upper (correction V - V) 2

lemma Parameter.normal (p : Parameter V) : Normal (J-center V) (mixed V) (center V) := by
  refine ⟨rfl,pos_scale (correction_root p.sym).pos (by norm_num),
    by rw [mixed,star_smul,star_trivial,p.sym],?_,?_,?_⟩
  · rw [center,smul_apply,correction_center p.sym p.centered,smul_zero]
  · rw [mixed,smul_apply,p.centered,smul_zero]
  · rw [mixed,center,smul_mul_assoc,mul_smul_comm,smul_smul,
      ← (correction_root p.sym).square,smul_mul_assoc,mul_smul_comm,smul_smul]
    module

lemma Parameter.cap (p : Parameter V) :
    Upper (center V + mixed V) 1 ∧ Upper (center V - mixed V) 1 := by
  constructor <;> intro f g hf hg
  · have ht := p.lower f g hf hg
    simp only [center,mixed,add_apply,sub_apply,smul_apply,inner_add_right,
      inner_sub_right,real_inner_smul_right] at ht ⊢
    linarith only [ht]
  · have ht := p.upper f g hf hg
    simp only [center,mixed,add_apply,sub_apply,smul_apply,inner_add_right,
      inner_sub_right,real_inner_smul_right] at ht ⊢
    linarith only [ht]

lemma Normal.recover (p : Normal D A K) (ha : Admissible 1 1 D A K) :
    ∃ V : Op, Parameter V ∧ D = J-K ∧ A = mixed V ∧ K = center V := by
  let V := (-2:ℝ) • A
  have hs : star V = V := by rw [show V = (-2:ℝ) • A from rfl,star_smul,star_trivial,p.sym]
  have he : correction V = (2:ℝ) • K := by
    apply (correction_root hs).unique
    refine ⟨pos_scale p.pos (by norm_num),?_⟩
    simp only [V,smul_mul_assoc,mul_smul_comm,smul_smul,p.square]
    module
  have hb : Bounded V := by
    obtain ⟨c,hc,hb⟩ := ha.bdA
    refine ⟨2*c,by positivity,bound_iff.mpr ?_⟩
    intro f g hf hg
    rw [show V = (-2:ℝ) • A from rfl,smul_apply,real_inner_smul_right,abs_mul,
      abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [bound_iff.mp hb f g hf hg]
  refine ⟨V,⟨hb,hs,?_,?_,?_⟩,p.relation,?_,?_⟩
  · rw [show V = (-2:ℝ) • A from rfl,smul_apply,p.a_one,smul_zero]
  · intro f g hf hg
    have ht := (p.cap ha.signed).2 f g hf hg
    rw [he]
    simp only [V,add_apply,sub_apply,smul_apply,inner_add_right,inner_sub_right,
      real_inner_smul_right] at ht ⊢
    linarith only [ht]
  · intro f g hf hg
    have ht := (p.cap ha.signed).1 f g hf hg
    rw [he]
    simp only [V,add_apply,sub_apply,smul_apply,inner_add_right,inner_sub_right,
      real_inner_smul_right] at ht ⊢
    linarith only [ht]
  · unfold mixed V; module
  · rw [center,he]; module

end SC.First
