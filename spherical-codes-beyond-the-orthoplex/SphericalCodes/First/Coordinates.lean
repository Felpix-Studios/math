import SphericalCodes.First.Passage
import SphericalCodes.Discrepancy.Projection

/-! # The paired coordinates on the subsequence of the direct passage -/
noncomputable section
namespace SC.First
open Kernel Filter EndStatement
open Matrix (gram gram_apply)
open SC.Rigidity (Idx Labels s w)
open scoped RealInnerProductSpace Topology

namespace Matching
variable {d : ℕ} {σ : ℝ} {x : Fin (2*d+2) → Space d} (r : Matching x σ)

def u (i : Idx d) := (1/2:ℝ) • (x (r.e (.inl i)) + x (r.e (.inr i)))
def v (i : Idx d) := (1/2:ℝ) • (x (r.e (.inl i)) - x (r.e (.inr i)))

def K := lift (gram ℝ r.u)
def A := lift (Matrix.of fun i j => ⟪r.u i,r.v j⟫)
def D := lift (1 - gram ℝ r.v)

def dev (a b : Bool) :=
  (gram ℝ (x ∘ r.e)).submatrix (side a) (side b) - w d • baseBlock d a b

lemma coordinates :
    let E := deviation x r.e
    r.K = (1/4:ℝ) • (E true true + E false false + E true false + E false true) ∧
    r.A = (1/4:ℝ) • (E true true - E false false - E true false + E false true) ∧
    r.D = s d • P (d+1) + w d • J -
      (1/4:ℝ) • (E true true + E false false - E true false - E false true) := by
  have h₁ : gram ℝ r.u = (1/4:ℝ) •
      (r.dev true true + r.dev false false + r.dev true false + r.dev false true) := by
    ext i j
    simp [gram_apply,u,dev,side,baseBlock,real_inner_smul_left,real_inner_smul_right,
      inner_add_left,inner_add_right]
    ring
  have h₂ : (Matrix.of fun i j => ⟪r.u i,r.v j⟫) = (1/4:ℝ) •
      (r.dev true true - r.dev false false - r.dev true false + r.dev false true) := by
    ext i j
    simp [gram_apply,u,v,dev,side,baseBlock,real_inner_smul_left,real_inner_smul_right,
      inner_add_left,inner_sub_right]
    ring
  have h₃ : 1 - gram ℝ r.v = s d • (1:Mat (d+1)) + w d • Constructions.avg (Fin (d+1)) -
      (1/4:ℝ) • (r.dev true true + r.dev false false - r.dev true false - r.dev false true) := by
    ext i j
    simp [gram_apply,v,dev,side,baseBlock,real_inner_smul_left,real_inner_smul_right,
      inner_sub_left,inner_sub_right,w,Constructions.proj]
    ring
  simp only [K,A,D,h₁,h₂,h₃,lift_sub,lift_smul,lift_add,lift_one,Discrepancy.lift_avg
    (show 0 < d+1 by omega),dev,deviation,and_self]

end Matching

variable {d : ℕ → ℕ} {σ : ℕ → ℝ} {x : ∀ n, Fin (2*d n+2) → Space (d n)}

/-- Direct passage to the three paired coordinate kernels, starting with
arbitrary codes at the first asymptotic ceiling. -/
theorem direct_coordinates (hd : Tendsto d atTop atTop)
    (hs : Tendsto (fun n => d n * σ n) atTop (𝓝 1))
    (hx : ∀ᶠ n in atTop, Code (x n) (σ n)) :
    ∃ (φ : ℕ → ℕ) (R : ∀ n, Matching (x (φ n)) (σ (φ n))) (V : Op),
      StrictMono φ ∧ Parameter V ∧ Tendsto (fun n => lift (R n).V) atTop (𝓝 V) ∧
      Tendsto (fun n => (R n).D) atTop (𝓝 (J - center V)) ∧
      Tendsto (fun n => (R n).A) atTop (𝓝 (mixed V)) ∧
      Tendsto (fun n => (R n).K) atTop (𝓝 (center V)) := by
  obtain ⟨φ,R,V,hφ,p,hv,h⟩ := direct hd hs hx
  have hw := (limits hd hs).1.comp hφ.tendsto_atTop
  have h₀ : Tendsto (fun n => s (d (φ n)) • P (d (φ n)+1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have ht : Tendsto (fun n => s (d (φ n))) atTop (𝓝 0) := by
      simpa [Function.comp_def,w] using hw.const_sub 1
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
    rw [norm_smul,Real.norm_of_nonneg (Rigidity.s_pos _).le]
    exact mul_le_of_le_one_right (Rigidity.s_pos _).le (norm_P_le _)
  have ht := h₀.add (hw.smul (tendsto_const_nhds (x := J)))
  rw [one_smul,zero_add] at ht
  refine ⟨φ,R,V,hφ,p,hv,?_,?_,?_⟩
  · have h' := ht.sub ((((h true true).add (h false false)).sub
      (h true false)).sub (h false true) |>.const_smul (1/4:ℝ))
    rw [show (1/4:ℝ) • (target V true true + target V false false -
      target V true false - target V false true) = center V by simp [target,center]; module] at h'
    exact h'.congr fun n => (R n).coordinates.2.2.symm
  · have h' := (((h true true).sub (h false false)).sub
      (h true false)).add (h false true) |>.const_smul (1/4:ℝ)
    rw [show (1/4:ℝ) • (target V true true - target V false false -
      target V true false + target V false true) = mixed V by simp [target,mixed]; module] at h'
    exact h'.congr fun n => (R n).coordinates.2.1.symm
  · have h' := (((h true true).add (h false false)).add
      (h true false)).add (h false true) |>.const_smul (1/4:ℝ)
    rw [show (1/4:ℝ) • (target V true true + target V false false +
      target V true false + target V false true) = center V by simp [target,center]; module] at h'
    exact h'.congr fun n => (R n).coordinates.1.symm

end SC.First
