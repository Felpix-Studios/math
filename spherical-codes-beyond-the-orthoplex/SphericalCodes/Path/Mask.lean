import SphericalCodes.Path.Defs

/-! # Fibers of the independent signs used by a symmetric circulant -/

noncomputable section
namespace SC.Path
open Constructions Offsets

variable {m : ℕ} [NeZero m]

lemma rkey_eq {x y : ZMod m} : rkey x = rkey y ↔ x = y ∨ x = -y := by
  constructor
  · intro h
    have hx := endpoints x
    have hy := endpoints y
    change x = rkey x ∨ x = -rkey x at hx
    change y = rkey y ∨ y = -rkey y at hy
    rw [h] at hx
    generalize rkey y = z at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy <;>
      simp only [hx,hy,neg_neg,true_or,or_true]
  · rintro (rfl|rfl)
    · rfl
    · simp [rkey,radius_neg]

lemma rkey_collision {i : ZMod m} (hi : i ≠ 0) :
    (Finset.univ.filter fun x => rkey (i-x) = rkey x).card ≤ 2 := by
  refine (Finset.card_le_card ?_).trans (halves_size i)
  intro x hx
  rcases rkey_eq.mp (Finset.mem_filter.mp hx).2 with h | h
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(sub_eq_iff_eq_add.mp h).symm⟩
  · exact (hi (by rw [sub_eq_iff_eq_add.mp h,neg_add_cancel])).elim

lemma rkey_size (i : ZMod m) : (Finset.univ.filter fun x => rkey x = i).card ≤ 2 := by
  have h : (Finset.univ.filter fun x => rkey x = i) ⊆ ({i,-i} : Finset (ZMod m)) := by
    intro x hx
    have hy : x = rkey x ∨ x = -rkey x := endpoints x
    rw [(Finset.mem_filter.mp hx).2] at hy
    simpa using hy
  exact (Finset.card_le_card h).trans ((Finset.card_insert_le _ _).trans (by simp))

omit [NeZero m] in
lemma column_flip (w : ZMod m → Bool) (i x : ZMod m) :
    column (turn i w) x = if rkey x = i then -column w x else column w x := by
  by_cases hx : x = 0
  · simp [hx,column]
  by_cases h : rkey x = i
  · simp [h,hx,column,turn]
    cases hw : w i <;> simp
  · simp [h,hx,column,turn]

def mask (m : ℕ) [NeZero m] (n : ℕ) : Mask (ZMod m) where
  key := rkey
  val w := raw (column w) n
  even w := ((column_signs w).raw n).1
  small w := ((column_signs w).raw n).le
  flip i w x := by
    simp only [raw,column_flip]
    split_ifs <;> simp
  negate w := by
    ext x
    have h : column (opposite w) x = -column w x := by
      by_cases hx : x = 0
      · simp [hx,column]
      cases hw : w (rkey x) <;> simp [column,opposite,hx,hw]
    simp only [raw,h,Pi.neg_apply]
    split <;> simp
  size i := (rkey_size i).trans (by decide)
  exc := {0}
  exc_card := by simp
  fibers i hi := (rkey_collision (by simpa using hi : i ≠ 0)).trans (by decide)

lemma mask_zero (w : ZMod m → Bool) : (mask m 0).val w = column w :=
  raw_zero (column_signs w).2.1

end SC.Path
