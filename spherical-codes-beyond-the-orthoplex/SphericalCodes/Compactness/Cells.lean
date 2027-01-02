import SphericalCodes.Kernel.Intervals

/-! # Consecutive cells and compact families of step functions -/

noncomputable section
namespace SC.Compactness
open SC.Kernel Finset
open scoped RealInnerProductSpace

private theorem initial_inner {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) (hc : 0 ≤ b) :
    ⟪ind 0 a, ind 0 b⟫ = min a b := by
  rw [ind_inner le_rfl hb, max_self, sub_zero, max_eq_left (le_min ha hc)]

private theorem initial_zero : ind 0 0 = 0 :=
  inner_self_eq_zero.mp (by rw [initial_inner le_rfl zero_le_one le_rfl, min_self])

theorem initial_add {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ind 0 a + ind a b = ind 0 b := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    initial_inner ha (hab.trans hb) ha, initial_inner ha (hab.trans hb) (ha.trans hab),
    initial_inner (ha.trans hab) hb ha, initial_inner (ha.trans hab) hb (ha.trans hab),
    ind_inner le_rfl (hab.trans hb), ind_inner ha hb, ind_inner le_rfl hb,
    min_self, min_eq_left hab, min_eq_right hab, max_self, max_eq_left ha, max_eq_right ha,
    sub_self, max_eq_left (sub_nonneg.mpr hab)]
  abel

theorem initial_continuous :
    Continuous (fun a : Set.Icc (0:ℝ) 1 => ind 0 a.val) := by
  refine Metric.continuous_iff.mpr fun b ε he => ⟨ε^2, by positivity, fun a hab => ?_⟩
  apply (sq_lt_sq₀ dist_nonneg he.le).mp
  rw [dist_eq_norm, norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    initial_inner a.property.1 a.property.2 a.property.1,
    initial_inner a.property.1 a.property.2 b.property.1,
    initial_inner b.property.1 b.property.2 b.property.1, min_self, min_self]
  rw [Subtype.dist_eq, Real.dist_eq] at hab
  rcases le_total a.val b.val with h|h
  · rw [min_eq_left h]
    linarith only [(abs_lt.mp hab).1]
  rw [min_eq_right h]
  linarith only [(abs_lt.mp hab).2]

variable {m : ℕ}

/-- The interval corresponding to one label, without normalization. -/
def cell (m : ℕ) (i : Fin m) : H := ind ((i:ℝ)/m) (((i:ℝ)+1)/m)

theorem initial_sum (k : ℕ) (hk : k ≤ m) :
    (∑ i : Fin m, if i.val < k then cell m i else 0) = ind 0 ((k:ℝ)/m) := by
  induction k with
  | zero => simp [initial_zero]
  | succ k ih =>
    let j : Fin m := ⟨k,hk⟩
    have h (i : Fin m) : (if i.val < k+1 then cell m i else 0) =
        (if i.val < k then cell m i else 0) + (if i = j then cell m i else 0) := by
      rcases lt_trichotomy i.val k with hi|hi|hi
      · have hne : i ≠ j := fun h => hi.ne (congrArg Fin.val h)
        simp [hi,hne,hi.trans (Nat.lt_succ_self _)]
      · have he : i = j := Fin.ext hi
        simp [he,j]
      · have hne : i ≠ j := fun h => hi.ne' (congrArg Fin.val h)
        simp [hne, hi.not_gt, not_lt.mpr (Nat.succ_le_of_lt hi)]
    rw [sum_congr rfl (fun i _ => h i), sum_add_distrib, ih (by omega),
      Fintype.sum_ite_eq', Nat.cast_succ]
    exact initial_add (by positivity)
      (div_le_div_of_nonneg_right (by linarith) (by positivity)) (right_le_one j)

variable {β : Type} [LinearOrder β]

def cut (S : Finset (Fin m)) : Set.Icc (0:ℝ) 1 := by
  refine ⟨(#S:ℝ)/m,by positivity,?_⟩
  by_cases hm : m = 0
  · simp [hm]
  exact (div_le_one (by positivity : (0:ℝ) < m)).mpr
    (by exact_mod_cast (show S.card ≤ m by simpa using card_le_univ S))

theorem fiber_eq (c : Fin m → β) (hc : Monotone c) (t : β) :
    (∑ i with c i = t, cell m i) =
      ind 0 (cut {i | c i ≤ t}).val - ind 0 (cut {i | c i < t}).val := by
  let A : Finset (Fin m) := {i | c i < t}
  let B : Finset (Fin m) := {i | c i ≤ t}
  change _ = ind 0 ((B.card:ℝ)/m) - ind 0 ((A.card:ℝ)/m)
  rw [← initial_sum _ (by simpa using card_le_univ B), ← initial_sum _ (by simpa using card_le_univ A),
    ← sum_sub_distrib, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  simp only [show i.val < B.card ↔ c i ≤ t from Tuple.lt_card_le_iff_apply_le_of_monotone hc,
    show i.val < A.card ↔ c i < t from Tuple.lt_card_lt_iff_apply_lt_of_monotone hc]
  rcases lt_trichotomy (c i) t with h|h|h
  · simp [h,h.le,h.ne]
  · simp [h]
  · simp [h.not_ge,h.not_gt,h.ne']

/-- A bounded number of intervals with fixed values gives a compact family. -/
theorem cells_compact [Fintype β] (v : β → ℝ) :
    ∃ K : Set H, IsCompact K ∧ ∀ (m : ℕ) (c : Fin m → β), Monotone c →
      (∑ i, v (c i) • cell m i) ∈ K := by
  let I := Set.Icc (0:ℝ) 1
  let f (p : β → I × I) : H := ∑ t, v t • (ind 0 (p t).2.val - ind 0 (p t).1.val)
  have hf : Continuous f := by
    refine continuous_finsetSum _ fun t _ => ?_
    have h1 : Continuous (fun p : β → I × I => ind 0 (p t).2.val) :=
      initial_continuous.comp (continuous_snd.comp (continuous_apply t))
    have h2 : Continuous (fun p : β → I × I => ind 0 (p t).1.val) :=
      initial_continuous.comp (continuous_fst.comp (continuous_apply t))
    exact (h1.sub h2).const_smul (v t)
  refine ⟨Set.range f, isCompact_range hf, fun m c hc => ?_⟩
  refine ⟨fun t => (cut {i | c i < t}, cut {i | c i ≤ t}), ?_⟩
  unfold f
  rw [← sum_fiberwise univ c]
  refine sum_congr rfl fun t _ => ?_
  rw [← fiber_eq c hc t, Finset.smul_sum]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

end SC.Compactness
