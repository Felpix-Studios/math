import PaperStatements
import SphericalCodes.Rigidity.Theorems
import SphericalCodes.Constructions.Density
import SphericalCodes.Constructions.Support

/-! # The complete equality test at a given order -/

noncomputable section
namespace SC
open EndStatement PaperStatements
open scoped RealInnerProductSpace

theorem exact_iff {d : ℕ} (hd : 10^6 ≤ d) :
    Feasible d (2*d+2) (1/((d:ℝ)+2)) ↔
      ∃ C D : Matrix (Fin (d+1)) (Fin (d+1)) ℝ, StochasticPair C D := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨_,C,D,h,_⟩ := Rigidity.necessity hd x hx
    exact ⟨C,D,h⟩
  · rintro ⟨C,D,h⟩
    exact Constructions.pair_feasible (Fintype.card_fin _) h

theorem pairs_finite (ι : Type) [Fintype ι] [DecidableEq ι] :
    Set.Finite {p : Matrix ι ι ℝ × Matrix ι ι ℝ | StochasticPair p.1 p.2} := by
  classical
  let f : Matrix ι ι ℝ × Matrix ι ι ℝ → ι → ι → Bool := fun p i j => decide (p.1 i j = 0)
  refine Set.Finite.of_injOn (f := f) (fun _ _ => Set.mem_univ _) ?_ Set.finite_univ
  · intro p hp q hq he
    obtain ⟨hc,hd⟩ := Constructions.support_unique hp hq (fun i j => by
      simpa [f] using congrFun (congrFun he i) j)
    exact Prod.ext hc hd

private def canonical {d : ℕ} (C D : Matrix (Order d) (Order d) ℝ)
    (i j : Order d ⊕ Order d) : ℝ :=
  let m : ℝ := Fintype.card (Order d)
  let ω := m / (m+1)
  let same := fun (B : Matrix (Order d) (Order d) ℝ) (i j : Order d) =>
    ω * ((if i = j then 1 else 0) + 1/m - 2 * B i j)
  let cross := fun (i j : Order d) => ω * (1/m - (if i = j then 1 else 0))
  Sum.elim (fun i => Sum.elim (same C i) (cross i))
    (fun j => Sum.elim (fun i => cross i j) (same D j)) i j

theorem finite_grams : FiniteGrams := by
  classical
  intro d hd
  let f := fun p : Labelling d × (Matrix (Order d) (Order d) ℝ × Matrix (Order d) (Order d) ℝ) =>
    fun i j => canonical p.2.1 p.2.2 (p.1.symm i) (p.1.symm j)
  have hf := ((Set.finite_univ (α := Labelling d)).prod (pairs_finite (Order d))).image f
  apply hf.subset
  rintro G ⟨x,hx,hg⟩
  obtain ⟨e,C,D,h,hX,hY,hXY⟩ := Rigidity.necessity hd x hx
  refine ⟨(e,C,D), ⟨Set.mem_univ _,h⟩, ?_⟩
  funext i j
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  change canonical C D (e.symm (e i)) (e.symm (e j)) = _
  rw [e.symm_apply_apply,e.symm_apply_apply,hg]
  rcases i with i|i <;> rcases j with j|j
  · exact (hX _ _).symm
  · exact (hXY _ _).symm
  · rw [real_inner_comm]
    exact (hXY _ _).symm
  · exact (hY _ _).symm

theorem equality_classification : Theorem_3_1 :=
  ⟨fun _ => Rigidity.necessity,
   fun _ _ _ => Constructions.pair_realization (Fintype.card_fin _),
   fun _ _ _ _ _ => Constructions.support_unique, finite_grams⟩

theorem matching : Proposition_3_4 := by
  intro d hd
  exact Rigidity.perfectMatching hd _ (by positivity) (by
    rw [mul_one_div_cancel (by positivity)]
    norm_num)

theorem stability : Stability :=
  ⟨2000000000, by norm_num, fun _ => Rigidity.stableMatching⟩

end SC
