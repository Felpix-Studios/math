import SphericalCodes.Discrepancy.Sequence
import SphericalCodes.Limit.Relabel
import SphericalCodes.Trace.Weak

/-!
# Persistence under common permutations

Conjugating by the lift of a permutation matrix does not increase
the operator norm. The sum of squared entries is unchanged. Thus no
choice of common permutations, even on a subsequence, makes the
mixed block converge strongly.
-/

noncomputable section
open scoped Matrix Topology
open Filter SC.Kernel SC.Limit
namespace SC.Discrepancy

variable {m : ℕ} (σ : Equiv.Perm (Fin m))

private def perm : Mat m := (1 : Mat m).submatrix σ id

private lemma perm_product : (perm σ)ᵀ * perm σ = 1 := by
  rw [perm,Matrix.transpose_submatrix,Matrix.transpose_one,
    Matrix.submatrix_mul_equiv _ _ _ σ,one_mul,Matrix.submatrix_id_id]

private lemma perm_norm : ‖lift (perm σ)‖ ≤ 1 := by
  have ht := CStarRing.norm_star_mul_self (x := lift (perm σ))
  rw [← lift_transpose,← lift_mul,perm_product,lift_one] at ht
  nlinarith [norm_P_le m]

private lemma perm_conjugate (B : Mat m) : perm σ * B * (perm σ)ᵀ = B.submatrix σ σ := by
  have he : perm σ * B = B.submatrix σ id := by
    ext i j
    simp [perm,Matrix.mul_apply,Matrix.one_apply]
  rw [he]
  ext i j
  simp [perm,Matrix.mul_apply,Matrix.one_apply]

lemma norm_permuted (B : Mat m) : ‖lift (B.submatrix σ σ)‖ ≤ ‖lift B‖ := by
  rw [← perm_conjugate,lift_mul,lift_mul,lift_transpose]
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (by rw [op_norm_star]; exact perm_norm σ)).trans ?_)
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (perm_norm σ))

lemma hsSq_permuted (B : Mat m) : hsSq (lift (B.submatrix σ σ)) = hsSq (lift B) := by
  rw [hsSq_lift,hsSq_lift]
  simp only [Matrix.submatrix_apply]
  rw [← Equiv.sum_comp σ (fun i => ∑ j, B i j ^ 2)]
  exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (fun j => B (σ i) j ^ 2)

private lemma permuted_sample (Z : Sample 2) (π : Equiv.Perm (Fin Z.m)) :
    ‖(Z.relabel π).A‖ ≤ ‖Z.A‖ ∧ hsSq (Z.relabel π).A = hsSq Z.A :=
  ⟨norm_permuted π (Blocks.A Z.Y), hsSq_permuted π (Blocks.A Z.Y)⟩

variable {X : ℕ → Sample 2}

lemma discrepancy (ha : Tendsto (fun n => (X n).A) atTop (𝓝 0))
    (hh : Tendsto (fun n => hsSq (X n).A) atTop (𝓝 1)) (u : ℕ → ℕ)
    (hu : Tendsto u atTop atTop) (π : (n : ℕ) → Equiv.Perm (Fin (X (u n)).m))
    (B : Op) (hb : HS B) :
    ¬ Strong (fun n => ((X (u n)).relabel (π n)).A) B := by
  let A (n : ℕ) := ((X (u n)).relabel (π n)).A
  have h₀ : Tendsto A atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    have ht := (ha.comp hu).norm
    rw [norm_zero] at ht
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (permuted_sample (X (u n)) (π n)).1) ht
  have h₁ : Tendsto (fun n => hsSq (A n)) atTop (𝓝 1) :=
    (hh.comp hu).congr fun n => (permuted_sample (X (u n)) (π n)).2.symm
  intro hs
  have hf : ∀ n, HS (A n) := fun _ => (lift_fin _).hs
  have hz : B = 0 := tendsto_nhds_unique (hs.op hb (Eventually.of_forall hf)) h₀
  have he := tendsto_nhds_unique (hsSq_of_strong hs hb hf) h₁
  have hzero : hsSq (0:Op) = 0 := by
    rw [← lift_zero 1,hsSq_lift]
    simp
  rw [hz,hzero] at he
  exact zero_ne_one he

end SC.Discrepancy
