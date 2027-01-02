import SphericalCodes.Recovery.Schur
import SphericalCodes.Kernel.Intervals

/-!
# The selected cells of an equal grid

Use indicators of integral one. On the omitted cells the table gets
independent antipodal axes of the original length.
-/

noncomputable section
open scoped RealInnerProductSpace Classical
open Module SC.Kernel SC.Fixed
namespace SC.Recovery

variable {m : ℕ} (s : Finset (Fin m))

def cell (i : Fin m) := Real.sqrt m • e m i

def space (s : Finset (Fin m)) := Submodule.span ℝ (Set.range (fun i : s => cell i.val))

instance : FiniteDimensional ℝ (space s) := by
  unfold space
  exact Module.Finite.span_of_finite ℝ (Set.finite_range _)

lemma space_dim : finrank ℝ (space s) ≤ s.card := by
  unfold space
  simpa only [Fintype.card_coe,Set.finrank] using
    (finrank_range_le_card (R := ℝ) (fun i : s => cell i.val))

lemma cell_mem {i : Fin m} (hi : i ∈ s) : cell i ∈ space s :=
  Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩

lemma cell_pair (i j : Fin m) :
    ⟪cell i,cell j⟫ = if i = j then (m:ℝ) else 0 := by
  rw [cell,cell,real_inner_smul_left,real_inner_smul_right,← mul_assoc,
    Real.mul_self_sqrt (by positivity),orthonormal_iff_ite.mp (e_orthonormal m)]
  split <;> simp

lemma cell_entry (B : Op) (i j : Fin m) :
    ⟪cell i,B (cell j)⟫ = (m:ℝ) * compress m B i j := by
  rw [cell,cell,map_smul,real_inner_smul_left,real_inner_smul_right,← mul_assoc,
    Real.mul_self_sqrt (by positivity)]
  rfl

lemma cell_upper {B : Op} {c : ℝ} (hb : Upper B c) (i j : Fin m) :
    ⟪cell i,B (cell j)⟫ ≤ c := by
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  rw [cell_entry,mul_comm]
  exact (le_div_iff₀ hp).mp (hb.compress _ _ _)

lemma cell_bound {B : Op} {c : ℝ} (hb : Bound B c) (i j : Fin m) :
    |⟪cell i,B (cell j)⟫| ≤ c := by
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  rw [cell_entry,abs_mul,abs_of_pos hp,mul_comm]
  exact (le_div_iff₀ hp).mp (hb.compress _ _ _)

def kept (i : Fin m) := if i ∈ s then cell i else 0
def pad (i : Fin m) (a : Bool) := sign a • kept sᶜ i

lemma kept_mem (i : Fin m) : kept s i ∈ space s := by
  unfold kept
  split
  · exact cell_mem s ‹_›
  · exact Submodule.zero_mem _

lemma pad_rank : (form (1 : Op) (fun t : Fin m × Bool => pad s t.1 t.2)).rank ≤ sᶜ.card :=
  (form_rank (space sᶜ) (fun _ => Submodule.smul_mem _ _ (kept_mem _ _))).trans
    (space_dim _)

lemma kept_pad (i j : Fin m) (a b : Bool) :
    sign a * sign b * ⟪kept s i,kept s j⟫ + ⟪pad s i a,pad s j b⟫ =
      if i = j then sign a * sign b * (m:ℝ) else 0 := by
  simp only [pad, kept, real_inner_smul_left, real_inner_smul_right, Finset.mem_compl]
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ s <;> simp only [hi,not_true_eq_false, not_false_eq_true, ite_true, ite_false,
      cell_pair,inner_zero_left] <;> ring
  · by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [hi,hj,hij,cell_pair]

lemma kept_upper {B : Op} {c : ℝ} (hc : 0 ≤ c) (hb : Upper B c) (i j : Fin m) :
    ⟪kept s i,B (kept s j)⟫ ≤ c := by
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
    simp [kept,hi,hj,hc,cell_upper hb]

end SC.Recovery
