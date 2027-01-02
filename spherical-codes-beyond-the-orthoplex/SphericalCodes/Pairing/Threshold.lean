import PaperStatements
import SphericalCodes.Pairing.Basic

/-! # Off-diagonal minima and the finite pairing threshold of Section 2 -/

noncomputable section
namespace SC
open EndStatement Finset
open scoped RealInnerProductSpace

variable {d n : ℕ} {s δ : ℝ} {x : Fin n → Space d}

lemma offdiag_nonempty (hn : 1 < n) (i : Fin n) : (univ.erase i).Nonempty := by
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j,hj⟩ := exists_ne i
  exact ⟨j,mem_erase.mpr ⟨hj,mem_univ _⟩⟩

/-- Removing the diagonal gives exactly the paper's row minimum. -/
theorem defect_eq_offdiag (h : Code x s) (hn : 1 < n) (i : Fin n) :
    defect x i = 1 + (univ.erase i).inf' (offdiag_nonempty hn i) (fun j => ⟪x i,x j⟫) := by
  obtain ⟨j,_,hj⟩ := exists_mem_eq_inf' (offdiag_nonempty hn i) (fun j => ⟪x i,x j⟫)
  rw [hj]
  refine (defect_le x i j).antisymm (le_inf' _ _ fun k _ => ?_)
  by_cases hk : k = i
  · subst k
    rw [h.1]
    exact add_le_add_right (abs_le.mp (code_abs h i j)).2 _
  · rw [← hj]
    exact add_le_add_right (inf'_le _ (mem_erase.mpr ⟨hk,mem_univ _⟩)) _

theorem totalDefect_eq_offdiag (h : Code x s) (hn : 1 < n) :
    PaperStatements.totalDefect x =
      ∑ i, (1 + (univ.erase i).inf' (offdiag_nonempty hn i) (fun j => ⟪x i,x j⟫)) :=
  sum_congr rfl fun i _ => defect_eq_offdiag h hn i

/-- Two partners of one label have mutual product at least the sharp threshold. -/
theorem partner_product (h : Code x s) (hδ : δ ≤ 1) {i j k : Fin n}
    (hj : 1 + ⟪x i,x j⟫ ≤ δ) (hk : 1 + ⟪x i,x k⟫ ≤ δ) :
    2*(1-δ)^2-1 ≤ ⟪x j,x k⟫ := by
  let u := (2*(1-δ)) • x i + x j + x k
  have hu : 0 ≤ ⟪u,u⟫ := real_inner_self_nonneg
  simp only [u,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,h.1] at hu
  rw [real_inner_comm (x i) (x j),real_inner_comm (x i) (x k),
    real_inner_comm (x j) (x k)] at hu
  linarith only [hu,mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr hδ),
    mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr hδ)]

theorem partner_unique_threshold (h : Code x s) (hs : s < 2*(1-δ)^2-1) (hδ : δ ≤ 1)
    {i j k : Fin n} (hj : 1 + ⟪x i,x j⟫ ≤ δ) (hk : 1 + ⟪x i,x k⟫ ≤ δ) : j = k :=
  Classical.byContradiction fun hne =>
    hs.not_ge ((partner_product h hδ hj hk).trans (h.2 j k hne))

theorem partner_min_threshold (h : Code x s) (hs : s < 2*(1-δ)^2-1) (hδ : δ ≤ 1)
    {i j : Fin n} (hj : 1 + ⟪x i,x j⟫ ≤ δ) :
    defect x i = 1 + ⟪x i,x j⟫ := by
  refine (defect_le _ _ _).antisymm (le_inf' _ _ fun k _ => ?_)
  rcases le_total (1 + ⟪x i,x k⟫) δ with hk | hk
  · rw [partner_unique_threshold h hs hδ hj hk]
  · exact hj.trans hk

/-- On the labels with small defect, taking the unique partner is a fixed-point-free
involution. Label each pair by its smaller endpoint. -/
theorem extract_threshold (h : Code x s) (hs : s < 2*(1-δ)^2-1) (hδ : δ ≤ 1) :
    ∃ m b, Nonempty (Pairing x δ m b) := by
  classical
  let near (i : Fin n) := defect x i ≤ δ
  have hm (i : Subtype near) : ∃ j : Subtype near, 1 + ⟪x i.val,x j.val⟫ ≤ δ := by
    obtain ⟨j,_,hj⟩ := exists_mem_eq_inf' (s := univ) ⟨i.val,mem_univ _⟩
      (fun j => 1 + ⟪x i.val,x j⟫)
    have hc : 1 + ⟪x i.val,x j⟫ ≤ δ := hj ▸ (show defect x i.val ≤ δ from i.property)
    refine ⟨⟨j,(defect_le x j i.val).trans ?_⟩,hc⟩
    rw [real_inner_comm]
    exact hc
  choose p hp using hm
  have hinv : Function.Involutive p := by
    intro i
    apply Subtype.ext
    exact partner_unique_threshold h hs hδ (hp (p i)) (by rw [real_inner_comm]; exact hp i)
  have hne (i : Subtype near) : i.val ≠ (p i).val := by
    intro he
    have hc := hp i
    rw [← he,h.1] at hc
    linarith
  let left (i : Subtype near) := i.val < (p i).val
  let swap : Subtype left ≃ {i // ¬ left i} := Equiv.subtypeEquiv (hinv.toPerm p) (by
    intro i
    change i.val < (p i).val ↔ ¬ (p i).val < (p (p i)).val
    rw [hinv i,not_lt]
    exact ⟨le_of_lt,fun hle => lt_of_le_of_ne hle (hne i)⟩)
  let g := (Fintype.equivFin (Subtype left)).symm
  let q := (Fintype.equivFin {i // ¬ near i}).symm
  let pairs := (Equiv.sumCongr g (g.trans swap)).trans (Equiv.sumCompl left)
  let e := (Equiv.sumCongr pairs q).trans (Equiv.sumCompl near)
  refine ⟨_,_,⟨e,fun i => hp (g i).val,fun j => lt_of_not_ge (q j).property,
    fun i => partner_min_threshold h hs hδ (hp (g i).val),fun i => ?_⟩⟩
  change defect x (p (g i).val).val = 1 + ⟪x (g i).val.val,x (p (g i).val).val⟫
  rw [real_inner_comm]
  exact partner_min_threshold h hs hδ (by rw [real_inner_comm]; exact hp (g i).val)

end SC
