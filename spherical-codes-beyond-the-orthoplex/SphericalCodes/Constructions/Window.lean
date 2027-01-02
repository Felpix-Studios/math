import SphericalCodes.Constructions.Alternating
import SphericalCodes.Constructions.Selection

/-!
# An alternating interval with a large positive cubic

An interval of radii 1 through 2k contains k² triples with first
radius between k+1 and 2k and second radius between 1 and k.
All nonzero summands in its cubic are positive by parity.
-/

noncomputable section
namespace SC.Constructions.Offsets

variable {m k : ℕ} [NeZero m]

def window (m k : ℕ) [NeZero m] : Finset (ZMod m) :=
  Finset.univ.filter fun x ↦ idx x ≤ k

def patch (k : ℕ) (x : ZMod m) := if idx x ≤ k then alt x else 0

lemma window_card (m k : ℕ) [NeZero m] : (window m k).card ≤ 4*(k+1) := by
  have ht : (window m k) ⊆ (Finset.range (k+1)).biUnion (fun i ↦ group m i) := by
    intro i hi
    have hn := (Finset.mem_filter.mp hi).2
    exact Finset.mem_biUnion.mpr ⟨idx i, Finset.mem_range.mpr (Nat.lt_succ_of_le hn),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  refine (Finset.card_le_card ht).trans (Finset.card_biUnion_le.trans ?_)
  apply le_trans (Finset.sum_le_sum (fun i _ ↦ group_size (m := m) i))
  simp [mul_comm]

lemma patch_even (m k : ℕ) [NeZero m] : sym (patch k : ZMod m → ℝ) := by
  intro x
  simp [patch]

omit [NeZero m] in
lemma patch_abs (x : ZMod m) : |patch k x| ≤ 1 := by
  unfold patch
  split
  · exact alt_le x
  · simp

lemma patch_active {x : ZMod m} (hx : patch k x ≠ 0) :
    patch k x = (-1:ℝ)^radius x ∧ 0 < radius x ∧ radius x ≤ 2*k := by
  unfold patch at hx ⊢
  by_cases hi : idx x ≤ k
  · rw [if_pos hi] at hx ⊢
    have hne : x ≠ 0 := fun he ↦ hx (by rw [he, alt_zero])
    have hn := mt (radius_zero x).mp hne
    unfold idx at hi
    exact ⟨if_neg hne, by omega, by omega⟩
  · simp [hi] at hx

private lemma sub_radius {a b : ℕ} (ha : a ≤ 2*k) (hb : b ≤ 2*k) (hm : 8*k < m) :
    radius ((a:ZMod m) - (b:ZMod m)) = a-b ∨ radius ((a:ZMod m) - (b:ZMod m)) = b-a := by
  rcases le_total b a with h | h
  · left
    rw [← Nat.cast_sub h, radius_cast (by omega)]
  · right
    rw [← radius_neg, neg_sub, ← Nat.cast_sub h, radius_cast (by omega)]

private lemma radii_even {x y : ZMod m} (hx : radius x ≤ 2*k) (hy : radius y ≤ 2*k)
    (hm : 8*k < m) : Even (radius x + (radius (x-y) + radius y)) := by
  rw [Nat.even_iff]
  let a := radius x
  let b := radius y
  have ha : a ≤ 2*k := hx
  have hb : b ≤ 2*k := hy
  have he : radius (x-y) = a-b ∨ radius (x-y) = b-a ∨ radius (x-y) = a+b := by
    rcases (show x = (a:ZMod m) ∨ x = -(a:ZMod m) from endpoints x) with h | h <;>
      rcases (show y = (b:ZMod m) ∨ y = -(b:ZMod m) from endpoints y) with h' | h' <;>
      rw [h, h']
    · rcases sub_radius ha hb hm with he | he <;> tauto
    · right; right
      rw [sub_neg_eq_add, ← Nat.cast_add, radius_cast (by omega)]
    · right; right
      rw [← neg_add', radius_neg, ← Nat.cast_add, radius_cast (by omega)]
    · rw [neg_sub_neg]
      rcases sub_radius hb ha hm with he | he <;> tauto
  change (a + (radius (x-y) + b)) % 2 = 0
  rcases he with h | h | h
  · by_cases hd : a < b
    · have hz : x-y = 0 := (radius_zero _).mp (by omega)
      have : a = b := congrArg radius (sub_eq_zero.mp hz)
      omega
    · omega
  · by_cases hd : b < a
    · have hz : x-y = 0 := (radius_zero _).mp (by omega)
      have : a = b := congrArg radius (sub_eq_zero.mp hz)
      omega
    · omega
  · omega

lemma triple_one (hm : 8*k < m) {x y : ZMod m} (hx : patch k x ≠ 0) (hy : patch k y ≠ 0)
    (hz : patch k (x-y) ≠ 0) : patch k x * (patch k (x-y) * patch k y) = 1 := by
  rw [(patch_active hx).1, (patch_active hz).1, (patch_active hy).1, ← pow_add, ← pow_add]
  exact (radii_even (patch_active hx).2.2 (patch_active hy).2.2 hm).neg_one_pow

lemma triple_nn (hm : 8*k < m) (x y : ZMod m) :
    0 ≤ patch k x * (patch k (x-y) * patch k y) := by
  by_cases hx : patch k x = 0
  · simp [hx]
  by_cases hy : patch k y = 0
  · simp [hy]
  by_cases hz : patch k (x-y) = 0
  · simp [hz]
  rw [triple_one hm hx hy hz]
  norm_num

lemma patch_ne {a : ℕ} (ha : 0 < a) (hb : a ≤ 2*k) (hm : 8*k < m) :
    patch k (a:ZMod m) ≠ 0 := by
  have hr : radius (a : ZMod m) = a := radius_cast (by omega)
  have he : (a : ZMod m) ≠ 0 := mt (radius_zero _).mpr (by omega)
  simp only [patch, idx, alt, if_neg he, hr, if_pos (show (a+1)/2 ≤ k by omega)]
  exact pow_ne_zero _ (by norm_num)

theorem patch_cubic (hm : 8*k < m) : (k:ℝ)^2 ≤ cubic (patch k : ZMod m → ℝ) := by
  let A := (Finset.Ioc k (2*k)).image (fun i : ℕ ↦ (i:ZMod m))
  let B := (Finset.Ioc 0 k).image (fun i : ℕ ↦ (i:ZMod m))
  have hinj {i j : ℕ} (hi : i ≤ 2*k) (hj : j ≤ 2*k) (h : (i:ZMod m) = (j:ZMod m)) : i = j := by
    have he := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (by omega : i < m), ZMod.val_natCast_of_lt (by omega : j < m)] at he
  have hA : A.card = k := by
    unfold A
    rw [Finset.card_image_of_injOn, Nat.card_Ioc]
    · omega
    · intro i hi j hj h
      exact hinj (Finset.mem_Ioc.mp hi).2 (Finset.mem_Ioc.mp hj).2 h
  have hB : B.card = k := by
    unfold B
    rw [Finset.card_image_of_injOn, Nat.card_Ioc]
    · omega
    · intro i hi j hj h
      replace hi := Finset.mem_Ioc.mp hi
      replace hj := Finset.mem_Ioc.mp hj
      exact hinj (by omega) (by omega) h
  simp only [cubic, dotProduct, cv_apply, Finset.mul_sum]
  calc
    _ = ∑ _x ∈ A, ∑ _y ∈ B, (1:ℝ) := by simp [hA,hB,sq]
    _ ≤ _ := by
      apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
        (fun x _ _ ↦ Finset.sum_nonneg (fun y _ ↦ triple_nn hm x y)))
      apply Finset.sum_le_sum
      intro x hx
      apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
        (fun y _ _ ↦ triple_nn hm x y))
      apply Finset.sum_le_sum
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      replace hi := Finset.mem_Ioc.mp hi
      replace hj := Finset.mem_Ioc.mp hj
      apply Eq.ge
      apply triple_one hm (patch_ne (by omega) (by omega) hm) (patch_ne (by omega) (by omega) hm)
      rw [← Nat.cast_sub (show j ≤ i by omega)]
      exact patch_ne (by omega) (by omega) hm

end SC.Constructions.Offsets
