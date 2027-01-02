import SphericalCodes.Constructions.Offsets

/-!
# Alternating signs on pairs of radii

Each complete group contributes zero to the signed count. At most
three offsets remain in the final incomplete group.
-/

noncomputable section
namespace SC.Constructions.Offsets

variable {m k j : ℕ} [NeZero m]

def alt (x : ZMod m) : ℝ := if x = 0 then 0 else (-1 : ℝ)^radius x

def labeled (u : ℕ → ℝ) (x : ZMod m) := alt x * u (idx x)

omit [NeZero m] in
@[simp] lemma alt_zero : alt (0 : ZMod m) = 0 := by simp [alt]
@[simp] lemma alt_neg (x : ZMod m) : alt (-x) = alt x := by simp [alt, radius_neg]

omit [NeZero m] in
lemma alt_abs (x : ZMod m) (hx : x ≠ 0) : |alt x| = 1 := by
  simp [alt, hx, abs_pow]

omit [NeZero m] in
lemma alt_le (x : ZMod m) : |alt x| ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (alt_abs x hx).le

omit [NeZero m] in
lemma labeled_abs (u : ℕ → ℝ) (hu : ∀ i, |u i| ≤ 1) (x : ZMod m) : |labeled u x| ≤ 1 := by
  rw [labeled, abs_mul]
  exact mul_le_one₀ (alt_le x) (abs_nonneg _) (hu _)

lemma neg_cast_val (hj : 0 < j) (hm : j < m) : (-(j : ZMod m)).val = m-j := by
  have : NeZero (j : ZMod m) := ⟨fun he ↦ by
    have h := (ZMod.val_eq_zero _).mpr he
    rw [ZMod.val_natCast_of_lt hm] at h
    omega⟩
  rw [ZMod.val_neg_of_ne_zero, ZMod.val_natCast_of_lt hm]

lemma group_complete (hj : 0 < j) (hm : 4*j < m) : group m j =
    {((2*j-1 : ℕ) : ZMod m), -((2*j-1 : ℕ) : ZMod m), ((2*j : ℕ) : ZMod m), -((2*j : ℕ) : ZMod m)} := by
  apply Finset.Subset.antisymm (group_subset _)
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  simp only [group, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hx with rfl | rfl | rfl | rfl <;>
    simp only [idx, radius_neg, radius_cast (show 2*(2*j-1) < m by omega),
      radius_cast (show 2*(2*j) < m by omega)] <;> omega

lemma group_sum_zero (u : ℕ → ℝ) (hm : 4*j < m) :
    ∑ x ∈ group m j, labeled u x = 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [group, labeled, Finset.sum_filter]
  let a : ZMod m := ((2*j-1 : ℕ) : ZMod m)
  let b : ZMod m := ((2*j : ℕ) : ZMod m)
  have ha : a.val = 2*j-1 := ZMod.val_natCast_of_lt (by omega)
  have hb : b.val = 2*j := ZMod.val_natCast_of_lt (by omega)
  have ha' : (-a).val = m-(2*j-1) := neg_cast_val (by omega) (by omega)
  have hb' : (-b).val = m-2*j := neg_cast_val (by omega) (by omega)
  have na : a ≠ 0 := fun he ↦ by rw [he, ZMod.val_zero] at ha; omega
  have nb : b ≠ 0 := fun he ↦ by rw [he, ZMod.val_zero] at hb; omega
  have ha₁ : a ∉ ({-a,b,-b} : Finset (ZMod m)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, ← (ZMod.val_injective m).eq_iff]
    omega
  have ha₂ : -a ∉ ({b,-b} : Finset (ZMod m)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, ← (ZMod.val_injective m).eq_iff]
    omega
  have hb₁ : b ∉ ({-b} : Finset (ZMod m)) := by
    simp only [Finset.mem_singleton, ← (ZMod.val_injective m).eq_iff]
    omega
  have hra : radius a = 2*j-1 := radius_cast (by omega)
  have hrb : radius b = 2*j := radius_cast (by omega)
  have hi : idx a = j := by rw [idx, hra]; omega
  have hi' : idx b = j := by rw [idx, hrb]; omega
  have hs : alt b = -alt a := by
    rw [alt, alt, if_neg nb, if_neg na, hra, hrb, show 2*j = 2*j-1+1 by omega, pow_succ]
    simp
  rw [group_complete hj hm, Finset.sum_insert ha₁, Finset.sum_insert ha₂, Finset.sum_insert hb₁,
    Finset.sum_singleton]
  simp only [labeled, alt_neg, idx_neg, hs, hi, hi']
  ring

lemma group_tail_size (h : 4*j ≥ m) : (group m j).card ≤ 3 := by
  have hs : group m j ⊆
      {((2*j-1 : ℕ) : ZMod m), -((2*j-1 : ℕ) : ZMod m), ((2*j : ℕ) : ZMod m)} := by
    intro x hx
    have hr := idx_radii (Finset.mem_filter.mp hx).2
    have he := endpoints x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hr with hr | hr
    · have hb := radius_bound x
      have hm : m = 2*j + 2*j := by omega
      have he' : ((2*j : ℕ) : ZMod m) = -((2*j : ℕ) : ZMod m) := by
        rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ← hm, ZMod.natCast_self]
      rw [hr, ← he'] at he
      tauto
    · rw [hr] at he
      tauto
  exact (Finset.card_le_card hs).trans ((Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))))

lemma labeled_total (u : ℕ → ℝ) :
    ∑ x : ZMod m, labeled u x = ∑ x ∈ group m ((m+2)/4), labeled u x := by
  let n := (m+2)/4
  have hi (x : ZMod m) (_ : x ∈ Finset.univ) : idx x ∈ Finset.range (n+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (idx_bound x))
  rw [← Finset.sum_fiberwise_of_maps_to hi, Finset.sum_eq_single n]
  · rfl
  · intro j hj hne
    rw [Finset.mem_range] at hj
    exact group_sum_zero u (by unfold n at *; omega)
  · simp

lemma labeled_balance (u : ℕ → ℝ) (hu : ∀ j, |u j| ≤ 1) :
    |∑ x : ZMod m, labeled u x| ≤ 3 := by
  rw [labeled_total]
  by_cases hm : 4*((m+2)/4) < m
  · rw [group_sum_zero _ hm, abs_zero]
    norm_num
  have hs : ((group m ((m+2)/4)).card : ℝ) ≤ 3 := by
    exact_mod_cast group_tail_size (not_lt.mp hm)
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((sum_bound (c := 1) (fun i _ ↦
    labeled_abs u hu i)).trans (by linarith only [hs]))

def coinSign (ω : Coins (ZMod m)) (j : ℕ) : ℝ := if ω (j : ZMod m) then 1 else -1

omit [NeZero m] in
@[simp] lemma coin_abs (ω : Coins (ZMod m)) (j : ℕ) : |coinSign ω j| = 1 := by
  unfold coinSign
  split <;> simp

def outer (m k : ℕ) [NeZero m] : Mask (ZMod m) where
  key := key
  val ω x := if idx x ≤ k then 0 else alt x * coinSign ω (idx x)
  even ω i := by simp
  small ω i := by
    split
    · norm_num
    · simpa only [abs_mul, coin_abs, mul_one] using alt_le i
  flip i ω j := by
    by_cases hj : key j = i
    · simp only [if_pos hj, coinSign, turn, show (idx j : ZMod m) = i from hj]
      split <;> simp
      split <;> simp_all
    · simp [coinSign, turn, hj, show (idx j : ZMod m) ≠ i from hj]
  negate ω := by
    ext i
    simp only [Pi.neg_apply, opposite, coinSign]
    split <;> simp
    split <;> simp_all
  size := key_size
  exc := {0,1,-1}
  exc_card := (Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
  fibers := key_fibers

lemma outer_apply (ω : Coins (ZMod m)) (x : ZMod m) :
    (outer m k).val ω x = if idx x ≤ k then 0 else alt x * coinSign ω (idx x) := rfl

end SC.Constructions.Offsets
