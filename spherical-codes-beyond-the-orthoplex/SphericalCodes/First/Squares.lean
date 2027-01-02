import SphericalCodes.First.Exhaust
import SphericalCodes.First.Converse

/-! # Detecting cell squares of value one -/
noncomputable section
namespace SC.First
open SC.Kernel ContinuousLinearMap Finset
open scoped RealInnerProductSpace
variable {m : ℕ} {K V : Op} {f g : H}

/-- A nonnegative test function supported in the given cell. -/
def OnCell (i : Fin m) (f : H) : Prop :=
  0 ≤ f ∧ ∀ j, j ≠ i → ⟪e m j,f⟫ = 0

/-- The equality of kernels with one on all the cell squares, tested
on arbitrary nonnegative functions in each cell. -/
def FullSquares (m : ℕ) (K : Op) : Prop :=
  ∀ i : Fin m, ∀ f g : H, OnCell i f → OnCell i g → ⟪f,K g⟫ = ⟪f,one⟫ * ⟪g,one⟫

lemma cell_self (i : Fin m) : OnCell i (e m i) := by
  refine ⟨e_nonneg _,fun j hj => ?_⟩
  rw [orthonormal_iff_ite.mp (e_orthonormal m),if_neg hj]

lemma OnCell.projection {i : Fin m} (hf : OnCell i f) :
    P m f = ⟪e m i,f⟫ • e m i := by
  rw [P_apply_sum,sum_eq_single i]
  · intro j _ hj; rw [hf.2 j hj,zero_smul]
  · simp

lemma OnCell.integral {i : Fin m} (hf : OnCell i f) :
    ⟪f,one⟫ = ⟪e m i,f⟫ * ⟪e m i,one⟫ := by
  rw [← real_inner_smul_left,← hf.projection,P_inner,P_one (Nat.zero_lt_of_lt i.isLt)]

lemma FullSquares.diag (h : FullSquares m K) (i : Fin m) :
    ⟪e m i,K (e m i)⟫ = 1/(m:ℝ) := by
  rw [h i _ _ (cell_self i) (cell_self i),e_one,← mul_inv,
    Real.mul_self_sqrt (by positivity),one_div]

lemma squares_of_diag (hk : P m * K * P m = K)
    (h : ∀ i, ⟪e m i,K (e m i)⟫ = 1/(m:ℝ)) : FullSquares m K := by
  intro i f g hf hg
  rw [← hk,op_apply,op_apply,← P_inner,hf.projection,hg.projection,map_smul,
    real_inner_smul_left,real_inner_smul_right,h,hf.integral,hg.integral,e_one]
  have he : (Real.sqrt m)⁻¹ * (Real.sqrt m)⁻¹ = 1/(m:ℝ) := by
    rw [← mul_inv,Real.mul_self_sqrt (by positivity),one_div]
  rw [← he]; ring

lemma Parameter.step_of_squares (p : Parameter V) (hm : 0 < m)
    (h : FullSquares m (center V)) : V = lift (compress m V) ∧ tr (center V) = 1 := by
  have hs : ∑ i, ⟪e m i,center V (e m i)⟫ = 1 := by
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    simp [h.diag,hm'.ne']
  have ht := surviving p.admissible
  have he := le_antisymm ht.2.2 (hs.symm.trans_le (trace_le ht.1 (e_orthonormal m)))
  exact ⟨exhaust_step ht.1 p.normal.pos (hs.trans he.symm) p.sym p.ker,he⟩

end SC.First
