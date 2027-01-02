import SphericalCodes.Pairing.Basic

/-! # Extracting a matching and keeping the original coordinates -/
noncomputable section

open EndStatement Finset
open scoped RealInnerProductSpace
namespace SC
variable {d n : ℕ} {s δ : ℝ} {x : Fin n → Space d}

private abbrev Edge (x : Fin n → Space d) (δ : ℝ) :=
  {p : Fin n × Fin n // p.1 < p.2 ∧ 1 + ⟪x p.1, x p.2⟫ ≤ δ}

private abbrev Outside (x : Fin n → Space d) (δ : ℝ) :=
  {i : Fin n // δ < defect x i}

private def enumerate (x : Fin n → Space d) (δ : ℝ) :
    (Edge x δ ⊕ Edge x δ) ⊕ Outside x δ → Fin n :=
  Sum.elim (Sum.elim (fun p => p.val.1) (fun p => p.val.2)) (fun p => p.val)

private theorem enumerate_bijective (h : Code x s) (hs : s < 1/8) (hδ : δ ≤ 1/4) :
    Function.Bijective (enumerate x δ) := by
  have hr (p : Edge x δ) : 1 + ⟪x p.val.2, x p.val.1⟫ ≤ δ := by
    rw [real_inner_comm]; exact p.property.2
  have l (p : Edge x δ) (q : Outside x δ) : p.val.1 ≠ q.val := by
    intro he
    have := q.property
    rw [← he] at this
    exact this.not_ge ((defect_le _ _ _).trans p.property.2)
  have r (p : Edge x δ) (q : Outside x δ) : p.val.2 ≠ q.val := by
    intro he
    have := q.property
    rw [← he] at this
    exact this.not_ge ((defect_le _ _ _).trans (hr p))
  have lr (p q : Edge x δ) : p.val.1 ≠ q.val.2 := by
    intro he
    have hq := hr q
    rw [← he] at hq
    have := partner_unique h hs hδ p.property.2 hq
    exact (lt_asymm p.property.1 (by rw [this, he]; exact q.property.1))
  constructor
  · rintro ((p | p) | p) ((q | q) | q) he <;> simp only [enumerate, Sum.elim_inl,
      Sum.elim_inr] at he
    · have hq := q.property.2
      rw [← he] at hq
      exact congrArg _ (congrArg _ (Subtype.ext (Prod.ext he (partner_unique h hs hδ p.property.2 hq))))
    · exact (lr _ _ he).elim
    · exact (l _ _ he).elim
    · exact (lr _ _ he.symm).elim
    · have hq := hr q
      rw [← he] at hq
      exact congrArg _ (congrArg _ (Subtype.ext (Prod.ext (partner_unique h hs hδ (hr p) hq) he)))
    · exact (r _ _ he).elim
    · exact (l _ _ he.symm).elim
    · exact (r _ _ he.symm).elim
    · exact congrArg _ (Subtype.ext he)
  · intro i
    by_cases hf : δ < defect x i
    · exact ⟨.inr ⟨i,hf⟩, rfl⟩
    obtain ⟨j, _, hj⟩ := exists_mem_eq_inf' (s := univ) ⟨i,mem_univ _⟩ (fun j => 1 + ⟪x i, x j⟫)
    have hc : 1 + ⟪x i, x j⟫ ≤ δ := hj ▸ le_of_not_gt hf
    rcases lt_trichotomy i j with hij | hij | hij
    · exact ⟨.inl (.inl ⟨(i,j),hij,hc⟩),rfl⟩
    · subst j; rw [h.1] at hc; linarith
    · rw [real_inner_comm] at hc
      exact ⟨.inl (.inr ⟨(j,i),hij,hc⟩),rfl⟩

theorem extract (h : Code x s) (hs : s < 1/8) (hδ : δ ≤ 1/4) :
    ∃ m b, Nonempty (Pairing x δ m b) := by
  classical
  let g := (Fintype.equivFin (Edge x δ)).symm
  let q := (Fintype.equivFin (Outside x δ)).symm
  let e := (Equiv.sumCongr (Equiv.sumCongr g g) q).trans
    (Equiv.ofBijective _ (enumerate_bijective h hs hδ))
  refine ⟨_, _, ⟨e, fun i => (g i).property.2, fun j => (q j).property,
    fun i => partner_min h hs hδ (g i).property.2, fun i => ?_⟩⟩
  change defect x (g i).val.2 = 1 + ⟪x (g i).val.1, x (g i).val.2⟫
  rw [real_inner_comm]
  exact partner_min h hs hδ (by rw [real_inner_comm]; exact (g i).property.2)

end SC
