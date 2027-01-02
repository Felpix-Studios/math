import SphericalCodes.Constructions.Patch
import SphericalCodes.Constructions.Balanced

/-!
# A balanced path

Except on the groups with large autocorrelations, change the alternating
interval to its negative, one group at a time. The rest of the column
does not change.
-/

noncomputable section
namespace SC.Constructions.Offsets

variable {m k : ℕ} [NeZero m] {R : ℝ}

def paint (k : ℕ) (ω : Coins (ZMod m)) (u : ℕ → ℝ) :=
  labeled (m := m) (fun j ↦ if j ≤ k then u j else coinSign ω j)

lemma paint_even (k : ℕ) (ω : Coins (ZMod m)) (u : ℕ → ℝ) : sym (paint k ω u) := by
  intro i
  simp [paint, labeled]

omit [NeZero m] in
lemma paint_bound (k : ℕ) (ω : Coins (ZMod m)) {u : ℕ → ℝ} (hu : ∀ j, |u j| = 1) (i : ZMod m) :
    |paint k ω u i| ≤ 1 := by
  apply labeled_abs
  intro j
  split <;> simp [hu]

lemma paint_diff (k : ℕ) (ω : Coins (ZMod m)) {u : ℕ → ℝ} (hu : ∀ j, |u j| = 1) :
    OnPatch (window m k) (paint k ω u - (outer m k).val ω) := by
  constructor
  · intro i
    rw [Pi.sub_apply, outer_apply]
    split
    · rw [sub_zero]
      exact paint_bound k ω hu i
    · rename_i hn
      simp [paint, labeled, hn]
  · intro i hi
    simp only [window, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [paint, labeled, outer_apply, hi]

lemma patch_on (m k : ℕ) [NeZero m] : OnPatch (window m k) (patch k) := by
  refine ⟨patch_abs, ?_⟩
  intro i hi
  simp only [window, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  simp [patch, hi]

structure Choice (m k : ℕ) [NeZero m] (R : ℝ) (ω : Coins (ZMod m)) : Prop where
  scale : Scale (ZMod m) R
  lower : 10^20 * R ≤ (k : ℝ)
  short : 8 * k < m
  size : ((window m k).card : ℝ) ≤ 10^21 * R
  fourth : len ((outer m k).val ω ⋆ᵣ (outer m k).val ω) ≤ 10^3 * R^2
  cube : |cubic ((outer m k).val ω)| ≤ 10^7 * R^2
  total : (∑ i ∈ window m k, |((outer m k).val ω ⋆ᵣ (outer m k).val ω) i|) ≤ 10^28 * R^2
  mixed : |(outer m k).val ω ⬝ᵥ (patch k ⋆ᵣ patch k)| ≤ 10^3 * R^2

lemma choice_exists (s : Scale (ZMod m) R) : ∃ k ω, Choice m k R ω := by
  have hp := s.pos
  let k := ⌈10^20 * R⌉₊
  have hk : 10^20 * R ≤ (k:ℝ) := Nat.le_ceil _
  have hk' : (k:ℝ) < 10^20 * R + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm := s.card
  rw [ZMod.card] at hm
  have hshort : 8*k < m := by
    have hle : (8:ℝ)*k < m := by
      linarith only [hm, hk', s.large, mul_le_mul_of_nonneg_right s.large hp.le]
    exact_mod_cast hle
  have hsize : ((window m k).card:ℝ) ≤ 10^21 * R := by
    have ha : ((window m k).card:ℝ) ≤ 4*((k:ℝ)+1) := by exact_mod_cast window_card m k
    linarith only [ha, hk', s.large]
  obtain ⟨ω, h₁, h₂, h₃, h₄⟩ := (outer m k).select s hsize ((patch_on m k).square s hsize)
  exact ⟨k, ω, s, hk, hshort, hsize, h₁, h₂, h₃, h₄⟩

def bad (R : ℝ) (k : ℕ) (ω : Coins (ZMod m)) :=
  (window m k).filter (fun i ↦ 10^29 * R < |((outer m k).val ω ⋆ᵣ (outer m k).val ω) i|)

def locked (R : ℝ) (k : ℕ) (ω : Coins (ZMod m)) :=
  ((bad R k ω).image idx).biUnion fun j ↦ group m j

def colors (R : ℝ) (k : ℕ) (ω : Coins (ZMod m)) (n j : ℕ) : ℝ :=
  if j ≤ n ∧ j ∉ (bad R k ω).image idx then -1 else 1

def walk (R : ℝ) (k : ℕ) (ω : Coins (ZMod m)) (n : ℕ) :=
  paint k ω (colors R k ω n)

variable {ω : Coins (ZMod m)}

lemma colors_abs (n j : ℕ) : |colors R k ω n j| = 1 := by
  unfold colors
  split <;> norm_num

lemma locked_subset (R : ℝ) (k : ℕ) (ω : Coins (ZMod m)) : locked R k ω ⊆ window m k := by
  intro i hi
  obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp hi
  obtain ⟨x, hx, h⟩ := Finset.mem_image.mp hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [(Finset.mem_filter.mp hij).2, ← h]
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2⟩

lemma walk_start : walk R k ω 0 = (outer m k).val ω + patch k := by
  ext i
  by_cases hi : i = 0
  · simp [walk, paint, labeled, hi, outer_apply, patch]
  · simp only [walk, paint, labeled, colors, Pi.add_apply, outer_apply, patch]
    have he : ¬idx i ≤ 0 := by simpa using hi
    by_cases h : idx i ≤ k <;> simp [h, he]

lemma walk_finish (i : ZMod m) (hi : i ∉ locked R k ω) :
    walk R k ω k i = ((outer m k).val ω - (patch k : ZMod m → ℝ)) i := by
  have hn : idx i ∉ (bad R k ω).image idx := fun h ↦ hi
    (Finset.mem_biUnion.mpr ⟨idx i, h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
  by_cases h : idx i ≤ k <;> simp [walk, paint, labeled, colors, outer_apply, patch, h, hn]

lemma walk_change {n : ℕ} {i : ZMod m} (hi : walk R k ω (n+1) i ≠ walk R k ω n i) :
    idx i = n+1 ∧ idx i ≤ k ∧ i ∉ bad R k ω := by
  have hk : idx i ≤ k := by
    by_contra hn
    simp [walk, paint, labeled, hn] at hi
  have hb : idx i ∉ (bad R k ω).image idx := by
    intro he
    simp [walk, paint, labeled, colors, he] at hi
  have hn : idx i = n+1 := by
    by_contra he
    have ha : idx i ≤ n+1 ↔ idx i ≤ n := by omega
    simp [walk, paint, labeled, colors, ha] at hi
  exact ⟨hn, hk, fun h ↦ hb (Finset.mem_image_of_mem _ h)⟩

namespace Choice
variable (C : Choice m k R ω)
include C

lemma locked_size : ((locked R k ω).card : ℝ) ≤ 4 * R := by
  have hp := C.scale.pos
  have hb : ((bad R k ω).card:ℝ) ≤ R := by
    apply (mul_le_mul_iff_left₀ (show 0 < 10^29 * R by positivity)).mp
    calc
      _ = ∑ _i ∈ bad R k ω, 10^29*R := by simp
      _ ≤ ∑ i ∈ bad R k ω, |((outer m k).val ω ⋆ᵣ (outer m k).val ω) i| :=
        Finset.sum_le_sum fun _ hi ↦ (Finset.mem_filter.mp hi).2.le
      _ ≤ ∑ i ∈ window m k, |((outer m k).val ω ⋆ᵣ (outer m k).val ω) i| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ abs_nonneg _)
      _ ≤ _ := by linarith only [C.total, sq_nonneg R]
  have ht : (locked R k ω).card ≤ (bad R k ω).card * 4 := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun i _ ↦ group_size (m := m) i)).trans ?_)
    simpa using Nat.mul_le_mul_right 4
      (Finset.card_image_le (s := bad R k ω) (f := idx))
  have hr : ((locked R k ω).card:ℝ) ≤ (bad R k ω).card * (4:ℝ) := by exact_mod_cast ht
  linarith only [hb,hr]

lemma regular {u : ℕ → ℝ} (hu : ∀ j, |u j| = 1) :
    SignRow R (paint k ω u) := by
  let b := (outer m k).val ω
  let v := paint k ω u - b
  have hv : sym v := (paint_even k ω u).sub ((outer m k).even ω)
  have h₁ := patch_fourth C.scale C.size ((outer m k).even ω) hv C.fourth (paint_diff k ω hu)
  have he : b+v = paint k ω u := by unfold v; abel
  change len ((b+v) ⋆ᵣ (b+v)) ≤ _ at h₁
  rw [he] at h₁
  refine ⟨paint_even _ _ _, by simp [paint, labeled], ?_, ?_, h₁⟩
  · intro i hi
    simp only [paint, labeled, abs_mul, alt_abs _ hi, one_mul]
    split <;> simp [hu]
  · apply labeled_balance
    intro i
    split <;> simp [hu]

lemma step (n : ℕ) : Step R (walk R k ω n) (walk R k ω (n+1)) := by
  have hs (j : ℕ) := paint_bound k ω (colors_abs (R := R) (k := k) (ω := ω) j)
  refine ⟨?_, ?_, ?_⟩
  · unfold walk paint
    rw [labeled_total, labeled_total]
    have h := C.short
    by_cases hk : k < (m+2)/4
    · apply Finset.sum_congr rfl
      intro i hi
      simp only [labeled, (Finset.mem_filter.mp hi).2, if_neg (not_le.mpr hk)]
    · have : 4*((m+2)/4) < m := by omega
      rw [group_sum_zero _ this, group_sum_zero _ this]
  · rw [mass, ← Finset.sum_subset (Finset.subset_univ (group m (n+1))) (by
      intro i _ hi
      have he : walk R k ω (n+1) i = walk R k ω n i := by
        by_contra hn
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (walk_change hn).1⟩)
      simp [he])]
    have hg : ((group m (n+1)).card:ℝ) ≤ 4 := by exact_mod_cast group_size (m := m) (n+1)
    refine (sum_bound (c := 2) ?_).trans (by linarith only [hg])
    intro i _
    exact (abs_sub _ _).trans (by unfold walk; linarith only [hs (n+1) i, hs n i])
  · intro i hi
    obtain ⟨_, hwin, hn⟩ := walk_change hi
    have hle : |((outer m k).val ω ⋆ᵣ (outer m k).val ω) i| ≤ 10^29 * R :=
      not_lt.mp (fun h ↦ hn (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwin⟩, h⟩))
    have hd := paint_diff k ω (colors_abs (R := R) (k := k) (ω := ω) n)
    exact (patch_cross (hs n) ((outer m k).small ω) hd hd i).trans
      (by linarith only [C.size, hle, C.scale.pos])

end Choice
end SC.Constructions.Offsets
