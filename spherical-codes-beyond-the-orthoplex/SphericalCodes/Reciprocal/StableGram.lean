import SphericalCodes.Reciprocal.Midpoint

/-! # Reciprocal approximation of the full Gram matrix -/
noncomputable section
namespace SC.Reciprocal
open Matrix SC.Rigidity SC.Constructions EndStatement Finset
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

def block (V : Matrix ι ι ℝ) :=
  fromBlocks (plus V) (-proj ι) (-proj ι) (minus V)

lemma block_bound (A B C D : Matrix ι ι ℝ) :
    ‖fromBlocks A B C D‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ := by
  have he : ‖fromBlocks A B C D‖^2 = ‖A‖^2 + ‖B‖^2 + ‖C‖^2 + ‖D‖^2 := by
    simp only [frob_sq,Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
      fromBlocks_apply₂₁,fromBlocks_apply₂₂,sum_add_distrib]
    abel
  apply le_of_sq_le_sq _ (by positivity)
  rw [he]
  nlinarith [mul_nonneg (norm_nonneg A) (norm_nonneg B),
    mul_nonneg (show 0 ≤ ‖A‖ + ‖B‖ by positivity) (norm_nonneg C),
    mul_nonneg (show 0 ≤ ‖A‖ + ‖B‖ + ‖C‖ by positivity) (norm_nonneg D)]

lemma block_error (p : Pair d) (V : Matrix (Idx d) (Idx d) ℝ) :
    gram ℝ (Sum.elim p.X p.Y) - w d • block V =
      fromBlocks (gram ℝ p.X - w d • plus V) p.E p.Eᵀ (gram ℝ p.Y - w d • minus V) := by
  rw [← error_eq]
  ext (i|i) (j|j) <;>
    simp only [block,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,gram_apply,
      Sum.elim_inl,Sum.elim_inr,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
      fromBlocks_apply₂₁,fromBlocks_apply₂₂,transpose_apply,Matrix.add_apply,
      Matrix.neg_apply,mul_neg,sub_neg_eq_add,cross,Matrix.of_apply]
  rw [real_inner_comm,proj_symm.apply]

lemma full_error (p : Pair d) (hsmall : p.r * p.B₀ ≤ 0.0000205) :
    ‖gram ℝ (Sum.elim p.X p.Y) - w d • block (centered (raw p))‖ ≤ 730 * ‖p.E‖ := by
  rw [block_error]
  refine (block_bound _ _ _ _).trans ?_
  rw [frobenius_norm_transpose]
  linarith only [(paired_error p hsmall).1,(paired_error p hsmall).2]

/-- Corollary 4.2. The matching and the matrix are obtained together.
The second bound tends to zero whenever m τ tends to zero. -/
theorem stableGram (hd : 10^15 ≤ d) (τ : ℝ) (ht : 0 ≤ τ)
    (hmt : τ ≤ 1 / 10^15 / ((d:ℝ)+1))
    (x : Fin (2*d+2) → Space d) (h : Code x (1 / ((d:ℝ)+2) + τ)) :
    ∃ (e : Labels d) (V : Matrix (Idx d) (Idx d) ℝ),
      V.IsSymm ∧ (∀ i, ∑ j, V i j = 0) ∧
      (∀ i j, |V i j| ≤ 17600 / m d) ∧
      ‖gram ℝ (x ∘ e) - w d • block V‖ ≤
        219000 * min (m d^2 * τ) (Real.sqrt (m d * τ)) := by
  obtain ⟨e,p,hpx,hpy,hpt,hr,hB⟩ := stablePair hd τ ht hmt x h
  have hd' : (10:ℝ)^15 ≤ d := by exact_mod_cast hd
  have hτ := (le_div_iff₀ (by positivity : 0 < (d:ℝ)+1)).mp hmt
  obtain ⟨hsmall,hE⟩ := small_error p (by unfold m; linarith)
    (by rw [hpt,m,mul_comm]; exact hτ) hr hB
  refine ⟨e,centered (raw p),centered_symm (raw_symm p),centered_row _,?_,?_⟩
  · intro i j
    refine (centered_entry (raw_entry p) i j).trans ?_
    rw [le_div_iff₀ (zero_lt_one.trans_le (m_ge d))]
    linarith only [hr]
  · have he : x ∘ e = Sum.elim p.X p.Y := by
      rw [hpx,hpy]
      funext i; cases i <;> rfl
    rw [he]
    rw [hpt] at hE
    linarith only [full_error p hsmall,hE]

end SC.Reciprocal
