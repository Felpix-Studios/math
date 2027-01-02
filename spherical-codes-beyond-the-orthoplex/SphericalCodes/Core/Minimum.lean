import Mathlib
import EndStatement

/-!
# The signed optimum

Compactness can be applied to configurations together with a proposed
ceiling in the interval [-1,1]. This avoids a convention for the maximum
of an empty set of off-diagonal entries.
-/

noncomputable section
open scoped RealInnerProductSpace
open EndStatement

namespace SC
variable {d m n : ℕ} {s t : ℝ} {ι κ : Type}

lemma code_mono {x : ι → Space d} (h : Code x s) (hst : s ≤ t) : Code x t :=
  ⟨h.1, fun i j hij => (h.2 i j hij).trans hst⟩

lemma code_comp {x : ι → Space d} (h : Code x s) {e : κ → ι} (he : Function.Injective e) :
    Code (x ∘ e) s :=
  ⟨fun i => h.1 (e i), fun _ _ hij => h.2 _ _ (he.ne hij)⟩

lemma code_norm {x : ι → Space d} (h : Code x s) (i : ι) : ‖x i‖ = 1 := by
  have hi := h.1 i
  rw [real_inner_self_eq_norm_sq] at hi
  nlinarith [norm_nonneg (x i)]

lemma code_abs {x : ι → Space d} (h : Code x s) (i j : ι) : |⟪x i, x j⟫| ≤ 1 := by
  simpa [code_norm h] using abs_real_inner_le_norm (x i) (x j)

lemma feasible_one (hd : 0 < d) : Feasible d n 1 := by
  let v : Space d := EuclideanSpace.single ⟨0,hd⟩ (1:ℝ)
  have h : ⟪v, v⟫ = 1 := by simp [v]
  exact ⟨fun _ => v, fun _ => h, fun _ _ _ => h.le⟩

lemma feasible_lower (hn : 2 ≤ n) (hs : Feasible d n s) : -1 ≤ s := by
  obtain ⟨x, hx⟩ := hs
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  exact (abs_le.mp (code_abs hx i j)).1.trans (hx.2 i j (by simp [i,j]))

theorem rho_le (hn : 2 ≤ n) (hs : Feasible d n s) : ρ d n ≤ s :=
  csInf_le (s := {r | Feasible d n r}) ⟨-1, fun _ ht => feasible_lower hn ht⟩ hs

theorem feasible_rho (hd : 0 < d) (hn : 2 ≤ n) : Feasible d n (ρ d n) := by
  let A : Set (Fin n → Space d) := {x | ∀ i, x i ∈ Metric.sphere 0 1}
  let B : Set ((Fin n → Space d) × ℝ) :=
    {p | ∀ i j, i ≠ j → ⟪p.1 i, p.1 j⟫ ≤ p.2}
  have hA : IsCompact A := isCompact_pi_infinite (fun _ => isCompact_sphere _ _)
  have hB : IsClosed B := by
    unfold B
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) continuous_snd
  let S := (A ×ˢ Set.Icc (-1:ℝ) 1) ∩ B
  have hS : IsCompact S := (hA.prod isCompact_Icc).inter_right hB
  have hs (x : Fin n → Space d) (t : ℝ) (hx : Code x t) (ht : t ≤ 1) : (x,t) ∈ S :=
    ⟨⟨fun i => by simp [code_norm hx],
      ⟨feasible_lower hn ⟨x,hx⟩, ht⟩⟩, hx.2⟩
  obtain ⟨z,hz⟩ := feasible_one (n := n) hd
  obtain ⟨⟨x,r⟩,hr,hmin⟩ := hS.exists_isMinOn ⟨(z,1), hs z 1 hz le_rfl⟩ continuous_snd.continuousOn
  have hx : Code x r := by
    refine ⟨fun i => ?_, hr.2⟩
    have hi : x i ∈ Metric.sphere 0 1 := hr.1.1 i
    simp [show ‖x i‖ = 1 by simpa using hi]
  refine ⟨x, code_mono hx (le_csInf (s := {t | Feasible d n t}) ⟨1, z, hz⟩ ?_)⟩
  rintro t ⟨y,hy⟩
  rcases le_total t 1 with ht | ht
  · exact hmin (hs y t hy ht)
  · exact le_trans (b := (1:ℝ)) hr.1.2.2 ht

theorem rho_mono (hd : 0 < d) (hn : 2 ≤ n) (hnm : n ≤ m) : ρ d n ≤ ρ d m := by
  obtain ⟨x,hx⟩ := feasible_rho hd (hn.trans hnm)
  exact rho_le hn ⟨_, code_comp hx (Fin.castLE_injective hnm)⟩

theorem gram_rank_le [Fintype ι] (x : ι → Space d) : (Matrix.gram ℝ x).rank ≤ d := by
  let A : Matrix (Fin d) ι ℝ := Matrix.of fun k i => x i k
  have h : Matrix.gram ℝ x = A.transpose * A := by
    ext i j
    simp [Matrix.gram_apply, A, Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, mul_comm]
  rw [h]
  exact (Matrix.rank_mul_le_right _ _).trans (by simpa using A.rank_le_card_height)

end SC
