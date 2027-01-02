import SphericalCodes.Reciprocal.Frobenius

/-!
# A unique fixed point for each coloring

The radius-four ball suffices in every order. The row identity controls
the image when tr H ≥ 2. Below that threshold the trace itself controls
the Frobenius norm. Minimize the displacement on this compact ball and
use strict contraction to show the minimum is zero.
-/
noncomputable section
namespace SC.Reciprocal
open Matrix SC.Spectral Finset Metric
open scoped Matrix.Norms.Frobenius
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V X Y E : Matrix ι ι ℝ}

structure Coloring (E : Matrix ι ι ℝ) : Prop where
  symm : E.IsSymm
  diag : ∀ i, E i i = 0
  sign : ∀ i j, i ≠ j → E i j = 1 ∨ E i j = -1

def step (E V : Matrix ι ι ℝ) := Matrix.of fun i j => E i j * S V i j

lemma trace_frob (h : V.PosSemidef) : ‖V‖^2 ≤ V.trace^2 := by
  rw [frob_trace,(isHermitian_iff_isSymm.mp h.isHermitian).eq,
    trace_sq h.isHermitian,trace_eig h.isHermitian]
  exact sum_sq_le_sq_sum_of_nonneg fun i _ => h.eigenvalues_nonneg i

lemma root_norm (h : V.IsSymm) : ‖H V‖^2 + 2*(H V).trace = ‖V‖^2 := by
  rw [frob_trace,frob_trace,(H_symm h).eq,h.eq,← H_square h,trace_add,trace_add]
  ring

lemma S_norm (h : V.IsSymm) [Nonempty ι] :
    ‖S V‖^2 ≤ ‖V‖^2 + 4 - 2*(H V).trace := by
  have hp := (H_psd h).dotProduct_mulVec_nonneg 1
  simp only [star_trivial, dotProduct,Pi.one_apply,one_mul,mulVec,mul_one] at hp
  have hm : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have ht := sum_congr (s₁ := univ) rfl fun i _ => row_square h i
  simp only [sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,
    mul_div_cancel₀ _ hm] at ht
  rw [frob_sq,frob_sq,Matrix.trace]
  simp only [Matrix.diag_apply]
  linarith only [ht,mul_nonneg (show 0 ≤ 4/(Fintype.card ι:ℝ) by positivity) hp]

namespace Coloring
variable (p : Coloring E)
include p

lemma symm_step (h : V.IsSymm) : (step E V).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [step,Matrix.of_apply,p.symm.apply i j,(S_symm h).apply i j]

lemma step_le (V : Matrix ι ι ℝ) : ‖step E V‖ ≤ ‖S V‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [frob_sq,frob_sq]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [step,Matrix.of_apply]
  by_cases h : i = j
  · subst j; rw [p.diag,zero_mul]; nlinarith
  rcases p.sign i j h with he | he <;> simp [he]

lemma step_ball (h : V.IsSymm) (hn : ‖V‖ ≤ 4) [Nonempty ι] : ‖step E V‖ ≤ 4 := by
  apply (p.step_le V).trans
  apply le_of_sq_le_sq _ (by norm_num : (0:ℝ) ≤ 4)
  have hu := S_norm h
  have hps := H_psd h
  rcases le_total 2 (H V).trace with h1 | h1
  · linarith only [hu,h1,pow_le_pow_left₀ (norm_nonneg _) hn 2]
  · linarith only [hu,root_norm h,trace_frob hps,pow_le_pow_left₀ hps.trace_nonneg h1 2]

lemma step_dist (X Y : Matrix ι ι ℝ) : ‖step E X - step E Y‖ ≤ ‖H X - H Y‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [frob_sq,frob_sq]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  simp only [step,Matrix.sub_apply,Matrix.of_apply,S_apply]
  by_cases h : i = j
  · subst j; rw [p.diag,zero_mul,zero_mul,sub_self]; nlinarith
  rcases p.sign i j h with he | he <;> rw [he] <;> exact le_of_eq (by ring)

lemma unique (hx : X.IsSymm) (hy : Y.IsSymm) (h1 : X = step E X) (h2 : Y = step E Y) :
    X = Y := by
  by_contra hne
  have hu := (p.step_dist X Y).trans_lt (H_strict hx hy hne)
  rw [← h1,← h2] at hu
  exact (lt_irrefl _) hu

lemma fixed [Nonempty ι] : ∃! V : Matrix ι ι ℝ, V.IsSymm ∧ V = step E V := by
  let B := closedBall (0 : Matrix ι ι ℝ) 4 ∩ {V | V.IsSymm}
  have hcompact : IsCompact B := (isCompact_closedBall _ _).inter_right
    (isClosed_eq continuous_id.matrix_transpose continuous_id)
  have hzero : (0 : Matrix ι ι ℝ) ∈ B :=
    ⟨mem_closedBall_self (by norm_num),isSymm_zero⟩
  have hcont : LipschitzOnWith 1 (step E) B := by
    apply LipschitzOnWith.of_dist_le_mul
    intro X hx Y hy
    rw [dist_eq_norm, dist_eq_norm,NNReal.coe_one,one_mul]
    exact (p.step_dist X Y).trans (H_lipschitz hx.2 hy.2)
  obtain ⟨A,hA,hmin⟩ := hcompact.exists_isMinOn ⟨_,hzero⟩
    ((continuousOn_id.sub hcont.continuousOn).norm)
  have hB : step E A ∈ B := by
    have h := hA.1
    rw [mem_closedBall,dist_zero_right] at h
    refine ⟨?_,p.symm_step hA.2⟩
    rw [mem_closedBall,dist_zero_right]
    exact p.step_ball hA.2 h
  have he : A = step E A := by
    by_contra hne
    have hlt := (p.step_dist A (step E A)).trans_lt (H_strict hA.2 hB.2 hne)
    exact hlt.not_ge (hmin hB)
  exact ⟨A,⟨hA.2,he⟩,fun _ hh => p.unique hh.1 hA.2 hh.2 he⟩

end Coloring
end SC.Reciprocal
