import PaperStatements
import SphericalCodes.First.CellValues
import SphericalCodes.Limit.Relabel

/-! # The three projected kernels on a common interval grid -/
noncomputable section
namespace SC.Interval
open Kernel
open PaperStatements.Interval (Grid OnCell)

private lemma lift_cells {m : ℕ} (M : Mat m) (w : Square) :
    Represents (lift M) w ↔
      (m = 0 → w = 0) ∧ ∀ i j, OnCell w i j (m * M i j) := by
  constructor
  · intro hw
    refine ⟨fun hm => ?_,hw.lift_values⟩
    subst m
    simpa using hw.unique (represents_lift M)
  · rintro ⟨h₀,h⟩
    by_cases hm : m = 0
    · subst m
      rw [h₀ rfl]
      simpa using represents_lift M
    have he := ((represents_op w).lift_iff (Nat.pos_of_ne_zero hm) M).mpr h
    rw [← he]
    exact represents_op w

variable {k : ℕ}

/-- The projected entries in the public statement represent precisely the
three lifts with the same permutation of the original pair labels. -/
theorem grid_iff (Z : Limit.Sample k) (p : Equiv.Perm (Fin Z.m)) (d a b : Square) :
    Grid Z p d a b ↔ Represents (Z.relabel p).D d ∧ Represents (Z.relabel p).A a ∧
      Represents (Z.relabel p).K b := by
  rw [Limit.Sample.D,Limit.Sample.A,Limit.Sample.K,lift_cells,lift_cells,lift_cells]
  constructor
  · rintro ⟨hz,h⟩
    exact ⟨⟨fun he => (hz he).1,fun i j => (h i j).1⟩,
      ⟨fun he => (hz he).2.1,fun i j => (h i j).2.1⟩,
      ⟨fun he => (hz he).2.2,fun i j => (h i j).2.2⟩⟩
  · rintro ⟨⟨hd,hd'⟩,⟨ha,ha'⟩,⟨hb,hb'⟩⟩
    exact ⟨fun he => ⟨hd he,ha he,hb he⟩,fun i j => ⟨hd' i j,ha' i j,hb' i j⟩⟩

theorem grid_id_iff (Z : Limit.Sample k) (d a b : Square) :
    Grid Z (Equiv.refl _) d a b ↔ Represents Z.D d ∧ Represents Z.A a ∧ Represents Z.K b :=
  grid_iff Z (Equiv.refl _) d a b

lemma exists_grid (Z : Limit.Sample k) (p : Equiv.Perm (Fin Z.m)) :
    ∃ d a b, Grid Z p d a b :=
  ⟨_,_,_,(grid_iff Z p _ _ _).mpr ⟨represents_lift _,represents_lift _,represents_lift _⟩⟩

end SC.Interval
