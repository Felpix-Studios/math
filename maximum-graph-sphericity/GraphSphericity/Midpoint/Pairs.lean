import GraphSphericity.Midpoint.Orientation

/-! # The two norm estimates for the paired columns -/

noncomputable section
namespace GS.Midpoint.Witness
open EndStatement GS.Odd Finset
open scoped RealInnerProductSpace

variable {d M k : ℕ} {c : Fin M → ℝ} {s μ p : ℝ}
variable (w : Witness c s μ d k)

def x := ∑ i, w.q i • w.a i
def z := ∑ i, w.q i • w.b i

lemma paired_bound :
    (1-s) * (∑ i, c i * w.q i^2) ≤ -⟪w.x,w.z⟫ + s := by
  have hr (i) : ⟪w.a i,w.z⟫ ≤ s - (1-s)*c i*w.q i := by
    simp only [z,inner_sum,real_inner_smul_right]
    calc
      _ ≤ ∑ j, (w.q j * s - if j = i then (1-s)*c i*w.q i else 0) := by
        refine sum_le_sum fun j _ => ?_
        by_cases hj : j = i
        · rw [hj,if_pos rfl,w.paired]
          exact le_of_eq (by ring)
        rw [if_neg hj,sub_zero]
        exact mul_le_mul_of_nonneg_left (w.cross i j (Ne.symm hj)) (w.qa j)
      _ = _ := by simp [sum_sub_distrib,← sum_mul,w.total]
  have ht := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hr i) (w.qa i)
  have he (i) : w.q i * (s - (1-s)*c i*w.q i) = w.q i * s - (1-s)*(c i*w.q i^2) := by
    ring
  simp only [he,sum_sub_distrib,← sum_mul,w.total,one_mul,← mul_sum] at ht
  simp only [x,sum_inner,real_inner_smul_left]
  linarith only [ht]

lemma pair_norm (hs' : s < 1) (he : s/(1-s) = p) (i) :
    ‖w.a i + w.b i‖^2 = 2*(1-s)*(C p - c i) := by
  rw [← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,inner_add_right,
    w.unitA,w.unitB,real_inner_comm (w.a i) (w.b i),w.paired]
  unfold C
  linarith only [(div_eq_iff (sub_pos.mpr hs').ne').mp he]

include w in
lemma cap (hs' : s < 1) (he : s/(1-s) = p) (i) : c i ≤ C p := by
  have h := sq_nonneg ‖w.a i + w.b i‖
  rw [w.pair_norm hs' he] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (mul_pos (by norm_num) (sub_pos.mpr hs')))

lemma sum_bound (hs' : s < 1) (he : s/(1-s) = p) :
    ‖w.x+w.z‖ ≤ √(2*(1-s)) * ∑ i, w.q i * √(C p - c i) := by
  have ht : 0 ≤ 2*(1-s) := mul_nonneg (by norm_num) (sub_nonneg.mpr hs'.le)
  rw [x,z,← sum_add_distrib,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← smul_add,norm_smul,Real.norm_eq_abs,abs_of_nonneg (w.qa i),
    ← Real.sqrt_sq (norm_nonneg _), w.pair_norm hs' he,Real.sqrt_mul ht]
  exact le_of_eq (by ring)

lemma average_bound {v : Space d} {a : Fin M → Space d}
    (ha : ∀ i, ⟪v,a i⟫ ≤ s) : ⟪v,∑ i, w.q i • a i⟫ ≤ s := by
  simp only [inner_sum,real_inner_smul_right]
  exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha i) (w.qa i)).trans_eq
    (by rw [← sum_mul,w.total,one_mul])

end GS.Midpoint.Witness
