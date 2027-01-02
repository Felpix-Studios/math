import SphericalCodes.Constructions.Moments

/-!
# Pairing offsets

In the cyclic group of order m, group the opposite offsets of radii
2j-1 and 2j together. A coin determines which of the two radii gets
the plus signs. Only the last group may be incomplete.
-/

noncomputable section
namespace SC.Constructions.Offsets

variable {m : ℕ} [NeZero m]

def radius (x : ZMod m) := min x.val (m-x.val)
def idx (x : ZMod m) := (radius x + 1) / 2
def key (x : ZMod m) : ZMod m := (idx x : ZMod m)

omit [NeZero m] in
lemma radius_bound (x : ZMod m) : 2*radius x ≤ m := by
  unfold radius
  omega

lemma radius_zero (x : ZMod m) : radius x = 0 ↔ x = 0 := by
  have := ZMod.val_lt x
  rw [← ZMod.val_eq_zero]
  unfold radius
  omega

lemma radius_neg (x : ZMod m) : radius (-x) = radius x := by
  by_cases h : x = 0
  · simp [h]
  have : NeZero x := ⟨h⟩
  unfold radius
  rw [ZMod.val_neg_of_ne_zero]
  have := ZMod.val_lt x
  omega

omit [NeZero m] in
lemma radius_cast {j : ℕ} (h : 2*j < m) : radius (j : ZMod m) = j := by
  rw [radius, ZMod.val_natCast_of_lt (by omega : j < m)]
  omega

lemma endpoints (x : ZMod m) : x = (radius x : ZMod m) ∨ x = -(radius x : ZMod m) := by
  by_cases hx : x.val ≤ m-x.val
  · left
    rw [radius, min_eq_left hx, ZMod.natCast_zmod_val]
  · right
    rw [radius, min_eq_right (by omega), Nat.cast_sub (ZMod.val_le _), ZMod.natCast_self,
      ZMod.natCast_zmod_val, zero_sub, neg_neg]

@[simp] lemma idx_neg (x : ZMod m) : idx (-x) = idx x := by simp [idx, radius_neg]
@[simp] lemma idx_zero (x : ZMod m) : idx x = 0 ↔ x = 0 := by
  rw [← radius_zero, idx]
  omega

omit [NeZero m] in
lemma idx_bound (x : ZMod m) : idx x ≤ (m+2)/4 := by
  have := radius_bound x
  unfold idx
  omega

lemma key_val (x : ZMod m) : (key x).val = idx x :=
  ZMod.val_natCast_of_lt (by have := idx_bound x; have := NeZero.pos m; omega)

omit [NeZero m] in
lemma idx_radii {x : ZMod m} {j : ℕ} (h : idx x = j) :
    radius x = 2*j ∨ radius x = 2*j-1 := by
  unfold idx at h
  omega

def group (m j : ℕ) [NeZero m] := Finset.univ.filter fun x : ZMod m ↦ idx x = j

lemma group_subset (j : ℕ) : group m j ⊆
    {((2*j-1 : ℕ) : ZMod m), -((2*j-1 : ℕ) : ZMod m), ((2*j : ℕ) : ZMod m), -((2*j : ℕ) : ZMod m)} := by
  intro x hx
  have hr := idx_radii (Finset.mem_filter.mp hx).2
  have he := endpoints x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hr with hr | hr <;> rw [hr] at he <;> tauto

lemma group_size (j : ℕ) : (group m j).card ≤ 4 := by
  refine (Finset.card_le_card (group_subset _)).trans ?_
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))))

lemma key_size (i : ZMod m) : (Finset.univ.filter fun x ↦ key x = i).card ≤ 4 := by
  refine le_trans (Finset.card_le_card ?_) (group_size (m := m) i.val)
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [← (Finset.mem_filter.mp hx).2, key_val]⟩

lemma key_close {x y : ZMod m} (h : key x = key y) :
    x-y = 0 ∨ x-y = 1 ∨ x-y = -1 ∨ x+y = 0 ∨ x+y = 1 ∨ x+y = -1 := by
  have he := congrArg ZMod.val h
  rw [key_val, key_val, idx, idx] at he
  have hr : (radius x : ZMod m) = (radius y : ZMod m) ∨
      (radius x : ZMod m) = (radius y : ZMod m) + 1 ∨
      (radius y : ZMod m) = (radius x : ZMod m) + 1 := by
    have : radius x = radius y ∨ radius x = radius y + 1 ∨ radius y = radius x + 1 := by omega
    rcases this with h | h | h <;> simp [h]
  generalize hx : radius x = a, hy : radius y = b at hr
  have h₁ := endpoints x
  have h₂ := endpoints y
  rw [hx] at h₁
  rw [hy] at h₂
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
    rcases hr with h | h | h <;> rw [h] <;> simp

def halves (y : ZMod m) := Finset.univ.filter fun x ↦ x + x = y

lemma halves_size (y : ZMod m) : (halves y).card ≤ 2 := by
  let t : Finset (ZMod m) := {((y.val/2 : ℕ) : ZMod m), (((y.val+m)/2 : ℕ) : ZMod m)}
  have ht : (halves y) ⊆ t := by
    intro x hx
    have he := (Finset.mem_filter.mp hx).2
    have hv := ZMod.val_lt x
    have ha : y.val = x.val+x.val ∨ y.val + m = x.val+x.val := by
      rw [← he, ZMod.val_add]
      by_cases h : x.val + x.val < m
      · exact Or.inl (Nat.mod_eq_of_lt h)
      · right
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    simp only [t, Finset.mem_insert, Finset.mem_singleton]
    rcases ha with h | h
    · left
      rw [show y.val/2 = x.val by omega, ZMod.natCast_zmod_val]
    · right
      rw [show (y.val+m)/2 = x.val by omega, ZMod.natCast_zmod_val]
  exact (Finset.card_le_card ht).trans ((Finset.card_insert_le _ _).trans (by simp))

lemma key_fibers (i : ZMod m) (hi : i ∉ ({0,1,-1} : Finset (ZMod m))) :
    (Finset.univ.filter fun x ↦ key (i-x) = key x).card ≤ 6 := by
  have ht : (Finset.univ.filter fun x ↦ key (i-x) = key x) ⊆
      halves i ∪ halves (i-1) ∪ halves (i+1) := by
    intro x hx
    have he := key_close (Finset.mem_filter.mp hx).2
    rw [sub_add_cancel] at he
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp only [Finset.mem_union, halves, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases he with h | h | h | h
    · left; left; linear_combination -h
    · left; right; linear_combination -h
    · right; linear_combination -h
    · tauto
  apply (Finset.card_le_card ht).trans
  have h₁ := Finset.card_union_le (halves i) (halves (i-1))
  have h₂ := Finset.card_union_le (halves i ∪ halves (i-1)) (halves (i+1))
  have := halves_size i
  have := halves_size (i-1)
  have := halves_size (i+1)
  omega

end SC.Constructions.Offsets
