import SphericalCodes.Compactness.Cells
import SphericalCodes.Compactness.Sorting
import SphericalCodes.Kernel.Embed

/-! # Common rearrangement of bounded step functions in L² -/

noncomputable section
namespace SC.Compactness
open SC.Kernel Finset Real

theorem compact_of_approx {X : Type} [MetricSpace X] [CompleteSpace X] (f : ℕ → X)
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ n, ∃ y ∈ K, dist (f n) y ≤ ε) :
    IsCompact (closure (Set.range f)) := by
  suffices h : TotallyBounded (Set.range f) from h.closure.isCompact_of_isClosed isClosed_closure
  refine Metric.totallyBounded_iff.mpr fun ε he => ?_
  obtain ⟨K,hK,hf⟩ := h (ε/2) (by positivity)
  obtain ⟨s,-,hs,hcov⟩ := hK.finite_cover_balls (show 0 < ε/2 by positivity)
  refine ⟨s,hs,?_⟩
  rintro _ ⟨n,rfl⟩
  obtain ⟨y,hy,hny⟩ := hf n
  obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (hcov hy)
  obtain ⟨ha,hya⟩ := Set.mem_iUnion.mp ha
  exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨ha, Metric.mem_ball.mpr
    (by linarith only [dist_triangle (f n) y a, hny, Metric.mem_ball.mp hya])⟩⟩

/-- Synthesis of the vector of normalized interval coefficients. -/
def step {m : ℕ} (x : Fin m → ℝ) : H := embed m (WithLp.toLp 2 x)

private theorem step_error {m : ℕ} (x v : Fin m → ℝ) {ε : ℝ} (he : 0 < ε)
    (h : ∀ i, |√(m:ℝ) * x i - v i| < ε) :
    dist (step x) (∑ i, v i • cell m i) ≤ ε := by
  by_cases hm : m = 0
  · subst m
    simpa [step,embed_apply] using he.le
  let z (i : Fin m) := (√(m:ℝ) * x i - v i) / √(m:ℝ)
  have hz : step x - (∑ i, v i • cell m i) = step z := by
    rw [step,step,embed_apply,embed_apply,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    change x i • (√(m:ℝ) • cell m i) - _ = z i • (√(m:ℝ) • cell m i)
    rw [smul_smul,smul_smul,← sub_smul,mul_comm (x i)]
    unfold z
    rw [div_mul_cancel₀ _ (by positivity)]
  rw [dist_eq_norm,hz,step,embed_norm]
  apply (sq_le_sq₀ (norm_nonneg _) he.le).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  refine (sum_le_sum (g := fun _ => ε^2 / (m:ℝ)) fun i _ => ?_).trans_eq ?_
  · change z i ^ 2 ≤ _
    unfold z
    rw [div_pow,sq_sqrt (by positivity)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i).le 2
  · rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, mul_div_cancel₀ _ (by positivity)]

/-- One permutation per matrix suffices to make every one of the countably
many families of step vectors relatively compact. -/
theorem vectors {α : Type} [Countable α] {m : ℕ → ℕ}
    (x : ∀ n, α → Fin (m n) → ℝ) (L : α → ℝ)
    (h : ∀ n a i, |√(m n:ℝ) * x n a i| ≤ L a) :
    ∃ p : ∀ n, Equiv.Perm (Fin (m n)), ∀ a,
      IsCompact (closure (Set.range fun n => step (x n a ∘ p n))) := by
  obtain ⟨p,hp⟩ := sorting (m := m) (fun n a i => √(m n:ℝ) * x n a i) L h
  refine ⟨p, fun a => compact_of_approx _ fun ε he => ?_⟩
  obtain ⟨β,instβ,ordβ,v,c,hc,hv⟩ := hp a ε he
  obtain ⟨K,hK,hm⟩ := cells_compact v
  exact ⟨K, hK, fun n => ⟨_, hm _ (c n) (hc n), step_error _ _ he (hv n)⟩⟩

end SC.Compactness
