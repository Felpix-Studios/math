import SphericalCodes.First.Squares
import SphericalCodes.Reciprocal.Dictionary

/-! # Finite equality inside the limit problem -/
noncomputable section
namespace SC.First
open SC.Kernel ContinuousLinearMap Finset EndStatement
open scoped RealInnerProductSpace Matrix
variable {m : ℕ} {V : Op} {B C D : Mat m}

lemma correction_lift (h : B.IsSymm) : correction (lift B) = lift (Reciprocal.H B) := by
  apply (correction_root (by rw [← lift_transpose,h.eq])).unique
  refine ⟨lift_pos (Reciprocal.H_psd h),?_⟩
  rw [← lift_mul,← lift_mul,← lift_add,← lift_add,Reciprocal.H_square h]

lemma center_lift (h : B.IsSymm) : center (lift B) = lift ((1/2:ℝ) • Reciprocal.H B) := by
  rw [center,correction_lift h,lift_smul]

lemma squares_of_pair (p : StochasticPair C D) : FullSquares m (center (lift (C-D))) := by
  rw [center_lift (p.hCsym.sub p.hDsym)]
  refine squares_of_diag (by rw [P_lift,lift_P]) ?_
  intro i
  rw [lift_coefficient,Matrix.smul_apply,smul_eq_mul,(Reciprocal.from_pair p).1.hdiag,
    Fintype.card_fin]
  ring

lemma lift_symm (h : star (lift B) = lift B) : B.IsSymm := by
  have ht := congrArg (compress m) h
  rwa [← lift_transpose,compress_lift,compress_lift] at ht

lemma lift_centered (h : lift B one = 0) (i : Fin m) : ∑ j, B i j = 0 := by
  have hm := Nat.zero_lt_of_lt i.isLt
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have he : ⟪e m i,lift B (P m one)⟫ = 0 := by rw [P_one hm,h,inner_zero_right]
  rw [P_apply_sum,map_sum,inner_sum] at he
  simp only [map_smul,real_inner_smul_right,lift_coefficient,e_one,← mul_sum] at he
  exact (mul_eq_zero.mp he).resolve_left (by positivity)

lemma lift_cap (p : Parameter (lift B)) (i j : Fin m) :
    Reciprocal.H B i j + |B i j| ≤ 2/(m:ℝ) := by
  have h := lift_symm p.sym
  have hu := p.upper.compress m i j
  have hl := p.lower.compress m i j
  simp only [correction_lift h,← lift_add,← lift_sub,compress_lift,Matrix.add_apply,
    Matrix.sub_apply] at hu hl
  rw [← le_sub_iff_add_le',abs_le]
  exact ⟨by linarith only [hl],by linarith only [hu]⟩

lemma lift_diag (p : Parameter (lift B)) (hm : 0 < m) (ht : tr (center (lift B)) = 1)
    (i : Fin m) : Reciprocal.H B i i = 2/(m:ℝ) := by
  have h := lift_symm p.sym
  rw [center_lift h,(tr_lift ((Reciprocal.H_psd h).smul (by norm_num : (0:ℝ) ≤ 1/2))).2] at ht
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.smul_apply,smul_eq_mul,← mul_sum] at ht
  have hu (i : Fin m) : Reciprocal.H B i i ≤ 2/(m:ℝ) := by
    linarith only [lift_cap p i i,abs_nonneg (B i i)]
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hs : ∑ i, Reciprocal.H B i i = ∑ _ : Fin m, 2/(m:ℝ) := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hm'.ne']
    linarith only [ht]
  exact (sum_eq_sum_iff_of_le (fun i _ => hu i)).mp hs i (mem_univ _)

lemma pair_of_step (p : Parameter (lift B)) (hm : 0 < m) (ht : tr (center (lift B)) = 1) :
    ∃ C D : Mat m, StochasticPair C D ∧ lift B = lift (C-D) := by
  have ha : Reciprocal.Admissible B (2/(Fintype.card (Fin m):ℝ)) := by
    rw [Fintype.card_fin]
    refine ⟨lift_symm p.sym,?_,lift_centered p.centered,lift_diag p hm ht,?_⟩
    · intro i
      have hu := lift_cap p i i
      rw [lift_diag p hm ht] at hu
      exact abs_eq_zero.mp (by linarith [abs_nonneg (B i i)])
    · intro i j _
      rw [Fintype.card_fin]
      exact lift_cap p i j
  refine ⟨_,_,Reciprocal.to_pair ha,congrArg lift ?_⟩
  rw [Reciprocal.left,Reciprocal.right,← smul_sub]
  module

/-- Corollary 7.2. No pointwise values on the measure-zero diagonal
enter the criterion. -/
theorem cells (p : Parameter V) (hm : 2 ≤ m) :
    ((∃ C D : Mat m, StochasticPair C D ∧ V = lift (C-D)) ↔ FullSquares m (center V)) ∧
    (FullSquares m (center V) ↔ V = lift (compress m V) ∧ tr (center V) = 1) := by
  have hs := p.step_of_squares (show 0 < m by omega)
  have hp : (V = lift (compress m V) ∧ tr (center V) = 1) →
      ∃ C D : Mat m, StochasticPair C D ∧ V = lift (C-D) := by
    rintro ⟨he,ht⟩
    rw [he] at p ht ⊢
    exact pair_of_step p (by omega) ht
  have hq : (∃ C D : Mat m, StochasticPair C D ∧ V = lift (C-D)) → FullSquares m (center V) := by
    rintro ⟨C,D,h,rfl⟩
    exact squares_of_pair h
  exact ⟨⟨hq,hp.comp hs⟩,⟨hs,hq.comp hp⟩⟩

end SC.First
