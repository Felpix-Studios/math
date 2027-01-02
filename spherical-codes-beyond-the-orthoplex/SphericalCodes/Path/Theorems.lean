import SphericalCodes.Path.Walk
import SphericalCodes.Path.Balance

/-!
# The two path lemmas of Appendix A

At every sufficiently large order, the walk of Lemma A.1 contains a
sign matrix whose exact coloring fixed point has the row-sum estimate
of Lemma A.2.
-/

noncomputable section
namespace SC.Path
open Constructions Filter

def Lemma_A_2 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ [NeZero m] (l : ℕ) (e : ℕ → ZMod m → ℝ), Walk l e →
    ∃ n ≤ l, ∃ (V : Matrix (ZMod m) (ZMod m) ℝ) (r : ℝ),
      V.IsSymm ∧ V = Reciprocal.step (Matrix.circulant (e n)) V ∧
      (∀ i, ∑ j, V i j = r) ∧
      |r| ≤ 10^11 * Real.sqrt (Real.log m) / (m:ℝ)^((3:ℝ)/2)

theorem balance_on_walk : Lemma_A_2 := by
  filter_upwards [scales] with m hm
  intro inst l e h
  have h₁ := Real.one_le_sqrt.mpr hm.1
  have h₂ : 0 < Real.sqrt m := Real.sqrt_pos_of_pos (by exact_mod_cast NeZero.pos m)
  have h₃ : (m:ℝ) = (Real.sqrt m)^2 := (Real.sq_sqrt (by positivity)).symm
  obtain ⟨n,hn,V,r,hv,he,hs,hr⟩ := balance h₂ h₃
    (by linarith only [h₁] : 1 ≤ 10^5 * Real.sqrt (Real.log m))
    hm.2.2.1 e h.sign h.count h.corr h.move
    (by linarith only [(abs_le.mp h.start).2,hm.2.2.2])
    (by linarith only [(abs_le.mp h.finish).1,hm.2.2.2])
  refine ⟨n,hn,V,r,hv,he,hs,hr.trans_eq ?_⟩
  rw [Real.sqrt_eq_rpow (m:ℝ),← Real.rpow_mul_natCast (Nat.cast_nonneg m),
    show (1:ℝ)/2 * (3:ℕ) = 3/2 by norm_num]
  ring

end SC.Path
