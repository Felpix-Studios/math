import GraphSphericity.Midpoint.Matching
import GraphSphericity.Loss.Scalar
import GraphSphericity.Spectral.Shift

/-! # Extracting the nearly antipodal pairs -/

noncomputable section
namespace GS.Midpoint
open EndStatement GS.Odd GS.Spectral
open scoped RealInnerProductSpace

/-- The partner map is an involution. Label the pairs by their smaller endpoints. -/
private theorem matching_of_unique {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (hsymm : ∀ i j, P i j = P j i) (hdiag : ∀ i, P i i < t)
    (hu : ∀ i j k, t ≤ P i j → t ≤ P i k → j = k) :
    ∃ M m, Nonempty (Matching P t M m) := by
  classical
  let near (i : Fin n) := ∃ j, t ≤ P i j
  have hm (i : Subtype near) : ∃ j : Subtype near, t ≤ P i.val j.val := by
    obtain ⟨j,hj⟩ := i.property
    exact ⟨⟨j,i.val,by rw [hsymm]; exact hj⟩,hj⟩
  choose p hp using hm
  have hinv : Function.Involutive p := by
    intro i
    apply Subtype.ext
    exact hu _ _ _ (hp (p i)) (by rw [hsymm]; exact hp i)
  have hne (i : Subtype near) : i.val ≠ (p i).val := by
    intro he
    have hc := hp i
    rw [← he] at hc
    exact (hdiag _).not_ge hc
  have hmax {i j} (h : t ≤ P i j) (k) : P i k ≤ P i j := by
    by_cases hk : t ≤ P i k
    · rw [hu _ _ _ hk h]
    exact (lt_of_not_ge hk).le.trans h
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
  refine ⟨_,_,⟨e,fun i => hp (g i).val,fun i => hmax (hp (g i).val),fun i => ?_,
    fun i j => lt_of_not_ge fun h => (q i).property ⟨j,h⟩⟩⟩
  change ∀ j, P (p (g i).val).val j ≤ P (g i).val.val (p (g i).val).val
  rw [hsymm (g i).val.val]
  exact hmax (by rw [hsymm]; exact hp (g i).val)

/-- The squared norm of the sum of two partners plus 2t times their common
endpoint supplies the required lower bound for their mutual product. -/
private theorem unique {d n : ℕ} {x : Fin n → Space d} {t s : ℝ}
    (hx : Code x s) (ht : 0 < t) (hb : s < 2*t^2-1) {i j k}
    (hj : ⟪x i,x j⟫ ≤ -t) (hk : ⟪x i,x k⟫ ≤ -t) : j = k := by
  by_contra hne
  let u := (2*t) • x i + x j + x k
  have hu : 0 ≤ ⟪u,u⟫ := real_inner_self_nonneg
  simp only [u,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,hx.1] at hu
  rw [real_inner_comm (x i) (x j),real_inner_comm (x i) (x k),
    real_inner_comm (x j) (x k)] at hu
  linarith only [hu,hb,hx.2 j k hne,mul_le_mul_of_nonneg_left hj ht.le,
    mul_le_mul_of_nonneg_left hk ht.le]

theorem extract {d : ℕ} {x : Fin (2*d+1) → Space d} {p s : ℝ}
    (hx : Code x s) (_hs : 0 < s) (hs' : s < 1) (he : s/(1-s) = p)
    (hp : 0 < p) (h12 : p ≤ 1/12) :
    ∃ M m, Nonempty (Matching (shift s x) (b p) M m) := by
  have ht := sub_pos.mpr hs'
  have hps := (div_eq_iff ht.ne').mp he
  obtain ⟨hb,hb'⟩ := Loss.threshold_sq hp h12
  let t := (1-s)*(b p - p)
  have hsq : s < 2*t^2-1 := by
    have h₁ : (1-s) * (1+p) = 1 := by linarith only [hps]
    have h₂ : (1-s) * C p = 1+s := by unfold C; linarith only [hps]
    have h₃ := mul_lt_mul_of_pos_left hb' (pow_pos ht 2)
    rw [show (1-s)^2 * (C p * (1+p)/2) = ((1-s)*C p) * ((1-s)*(1+p))/2 by ring,
      h₁,h₂] at h₃
    unfold t
    linarith only [h₃]
  have hd (i) : shift s x i i < b p := by rw [shift_diag]; exact Loss.b_pos hp
  have hn (i j) (h : b p ≤ shift s x i j) : ⟪x i,x j⟫ ≤ -t := by
    have hne : i ≠ j := fun e => (hd i).not_ge (e.symm ▸ h)
    rw [shift_offdiag s x hne,le_div_iff₀ ht] at h
    unfold t
    linarith only [h,hps]
  exact matching_of_unique _ _ (fun i j => (shift_symm s x).apply j i) hd
    fun i j k hj hk => unique hx (mul_pos ht hb) hsq (hn i j hj) (hn i k hk)

end GS.Midpoint
