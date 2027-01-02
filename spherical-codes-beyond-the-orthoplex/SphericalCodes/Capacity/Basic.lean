import PaperStatements
import Mathlib
import SphericalCodes.Affine.Padding

/-! # Existence of the capacity and inversion of the signed optimum -/

noncomputable section
namespace SC.Capacity
open EndStatement
open scoped RealInnerProductSpace
variable {s t : ℝ} {d n k : ℕ}

/-- A finite cover by balls of less than half the minimum distance bounds
the number of labels, uniformly over all codes at the given ceiling. -/
theorem bounded (d : ℕ) (hs : s < 1) : BddAbove {n : ℕ | Feasible d n s} := by
  let r := Real.sqrt (2 - 2*s)
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨A,_,hA,hcov⟩ := (isCompact_sphere (0 : Space d) 1).finite_cover_balls
    (show 0 < r/2 by positivity)
  let _ := hA.fintype
  refine ⟨Fintype.card A, ?_⟩
  rintro n ⟨x,h⟩
  have hc (i : Fin n) : ∃ a : A, dist (x i) a.val < r / 2 := by
    have hh := hcov (show x i ∈ Metric.sphere (0 : Space d) 1 by simp [code_norm h])
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hh
    obtain ⟨ha',hax⟩ := Set.mem_iUnion.mp ha
    exact ⟨⟨a,ha'⟩,hax⟩
  choose f hf using hc
  have hi : Function.Injective f := by
    intro i j he
    by_contra hij
    have hlt : dist (x i) (x j) < r := by
      have h1 := hf i
      rw [he] at h1
      linarith only [h1, hf j, dist_triangle_right (x i) (x j) (f j).val]
    have hsq := pow_lt_pow_left₀ hlt dist_nonneg (by decide : (2 : ℕ) ≠ 0)
    rw [dist_eq_norm_sub, norm_sub_sq_real, code_norm h, code_norm h,
      show r^2 = 2 - 2*s from Real.sq_sqrt (by linarith)] at hsq
    linarith only [hsq, h.2 _ _ hij]
  simpa using Fintype.card_le_of_injective f hi

theorem feasible_capacity (d : ℕ) (hs : s < 1) : Feasible d (capacity d s) s := by
  have hz : Feasible d 0 s := ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  exact Nat.sSup_mem ⟨0,hz⟩ (bounded d hs)

theorem le_capacity_iff (hs : s < 1) : n ≤ capacity d s ↔ Feasible d n s := by
  constructor
  · intro hn
    obtain ⟨x,h⟩ := feasible_capacity d hs
    exact ⟨_, code_comp h (Fin.castLE_injective hn)⟩
  exact fun h => le_csSup (bounded d hs) h

theorem base_le (d : ℕ) (hs : 0 ≤ s) (ht : s < 1) : 2*d ≤ capacity d s := by
  obtain ⟨z,hz⟩ := SC.Affine.orthoplex d
  let e := (Fintype.equivFinOfCardEq
    (show Fintype.card (Fin d ⊕ Fin d) = 2*d by simp [two_mul])).symm
  exact (le_capacity_iff ht).mpr ⟨_, code_comp (code_mono hz hs) e.injective⟩

theorem excess_mono (d : ℕ) (hst : s ≤ t) (ht : t < 1) : excess d s ≤ excess d t := by
  apply Nat.sub_le_sub_right
  apply (le_capacity_iff ht).mpr
  obtain ⟨x,h⟩ := feasible_capacity d (hst.trans_lt ht)
  exact ⟨x,code_mono h hst⟩

theorem le_excess_iff (hs : 0 ≤ s) (ht : s < 1) :
    k ≤ excess d s ↔ Feasible d (2*d+k) s := by
  rw [← le_capacity_iff ht, excess]
  have := base_le d hs ht
  omega

theorem le_excess_iff_rho (hd : 0 < d) (hs : 0 ≤ s) (ht : s < 1) :
    k ≤ excess d s ↔ ρ d (2*d+k) ≤ s := by
  rw [le_excess_iff hs ht]
  constructor
  · exact rho_le (by omega)
  intro he
  obtain ⟨x,h⟩ := feasible_rho (n := 2*d+k) hd (by omega)
  exact ⟨x, code_mono h he⟩

theorem excess_lt_iff (hd : 0 < d) (hs : 0 ≤ s) (ht : s < 1) :
    excess d s < k ↔ s < ρ d (2*d+k) := by
  rw [← not_le, le_excess_iff_rho hd hs ht, not_le]

end SC.Capacity
