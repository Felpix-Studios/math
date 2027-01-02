import SphericalCodes.Fixed.Energy

/-!
# Cells with uniform row estimates

Use the simultaneous tests to remove a controlled total mass of cells.
The remaining cells give small correlations against every function of
mean zero on those cells, even when it depends on the cell being tested.
-/

noncomputable section
open scoped BigOperators Classical
open Finset
namespace SC.Fixed.Energy

variable {I P : Type} [Fintype I] (L : I → P)

def ind (s : P) (i : I) : ℝ := if L i = s then 1 else 0
def mass (s : P) := 𝔼 i, ind L s i
def row (s : P) (f : I → ℝ) := 𝔼 i, ind L s i * f i
def coeff (s : P) (i : I) := ind L s i / mass L s

omit [Fintype I] in
lemma ind_nonneg (s : P) (i : I) : 0 ≤ ind L s i := by
  simp [ind]; split <;> norm_num

lemma mass_nonneg (s : P) : 0 ≤ mass L s :=
  expect_nonneg fun i _ => ind_nonneg L s i

lemma coeff_nonneg (s : P) (i : I) : 0 ≤ coeff L s i :=
  div_nonneg (ind_nonneg L s i) (mass_nonneg L s)

lemma coeff_sum (s : P) (hs : 0 < mass L s) : (𝔼 i, coeff L s i) = 1 := by
  unfold coeff
  rw [← expect_div]
  exact div_self hs.ne'

lemma coeff_product (s t : P) (hs : 0 < mass L s) :
    (𝔼 i, coeff L s i * coeff L t i) = if s = t then (mass L s)⁻¹ else 0 := by
  by_cases h : s = t
  · subst t
    rw [if_pos rfl]
    calc
      _ = 𝔼 i, coeff L s i / mass L s := by
        refine expect_congr rfl fun i _ => ?_
        unfold coeff ind
        split <;> ring
      _ = _ := by rw [← expect_div, coeff_sum L s hs, one_div]
  · rw [if_neg h]
    refine expect_eq_zero fun i _ => ?_
    unfold coeff ind
    by_cases hi : L i = s
    · simp [hi,h]
    · simp [hi]

lemma coeff_row (s : P) (f : I → ℝ) :
    (𝔼 i, coeff L s i * f i) = row L s f / mass L s := by
  simp only [row, coeff, div_mul_eq_mul_div, expect_div]

variable [Fintype P]

lemma rows (f : P → I → ℝ) : (∑ s, row L s (f s)) = 𝔼 i, f (L i) i := by
  simp only [row, ← expect_sum_comm]
  refine expect_congr rfl fun i _ => ?_
  simp [ind]

lemma masses [Nonempty I] : ∑ s, mass L s = 1 := by
  simpa [row, mass] using rows L (fun _ _ => 1)

lemma vanishes_iff (z : I → ℝ) : Vanishes L z ↔ ∀ s, row L s z = 0 := by
  constructor
  · intro h s
    exact h (fun t => if t = s then 1 else 0)
  · intro h g
    rw [← rows L (fun s i => g s * z i)]
    refine sum_eq_zero fun s _ => ?_
    simpa only [row, mul_expect, mul_left_comm (g s)] using
      congrArg (g s * ·) (h s) |>.trans (mul_zero (g s))

def RowBound (B : I → I → ℝ) (τ : ℝ) (s : P) : Prop :=
  ∀ z : I → ℝ, (𝔼 j, z j ^ 2) ≤ 1 → Vanishes L z →
    row L s (fun i => 𝔼 j, B i j * z j) ≤ mass L s * τ

variable {L} {B : Bool → I → I → ℝ} {η τ : ℝ}

lemma Regular.bad_mass [Nonempty I] (hr : Regular B L η) (a : Bool) (hτ : 0 < τ) :
    (∑ s, if RowBound L (B a) τ s then 0 else mass L s) ≤ η / τ := by
  have hx : ∀ s, ∃ z : I → ℝ, (𝔼 j, z j ^ 2) ≤ 1 ∧ Vanishes L z ∧
      (if RowBound L (B a) τ s then 0 else mass L s) * τ ≤
        row L s (fun i => 𝔼 j, B a i j * z j) := by
    intro s
    by_cases hs : RowBound L (B a) τ s
    · exact ⟨fun _ => 0, by simp, by intro g; simp, by simp [hs, row]⟩
    · rw [if_neg hs]
      unfold RowBound at hs
      push Not at hs
      obtain ⟨z,hz,hv,ht⟩ := hs
      exact ⟨z,hz,hv,ht.le⟩
  choose z hz hv htest using hx
  rw [le_div_iff₀ hτ, sum_mul]
  refine (sum_le_sum (fun s _ => htest s)).trans ?_
  rw [rows L (fun s i => 𝔼 j, B a i j * z s j)]
  simpa using hr a (fun _ => 1) z (by simp) hz hv

variable (L) (B)

def cells (g : P → Bool) (τ γ : ℝ) : Finset P :=
  univ.filter fun s => g s = true ∧ γ ≤ mass L s ∧ ∀ a, RowBound L (B a) τ s

lemma mem_cells {g : P → Bool} {s : P} {γ : ℝ} :
    s ∈ cells L B g τ γ ↔ g s = true ∧ γ ≤ mass L s ∧ ∀ a, RowBound L (B a) τ s := by
  simp [cells]

variable {L B}

lemma Regular.discard [Nonempty I] (hr : Regular B L η) (g : P → Bool)
    {γ : ℝ} (hτ : 0 < τ) (hγ : 0 ≤ γ) :
    (𝔼 i, if L i ∈ cells L B g τ γ then 0 else (1 : ℝ)) ≤
      (𝔼 i, if g (L i) then 0 else (1 : ℝ)) + Fintype.card P * γ + 2 * (η / τ) := by
  have hsplit (f : P → Prop) [DecidablePred f] :
      (𝔼 i, if f (L i) then 0 else (1 : ℝ)) =
      ∑ s, if f s then 0 else mass L s := by
    rw [← rows L (fun s _ => if f s then 0 else 1)]
    refine sum_congr rfl fun s _ => ?_
    by_cases hs : f s <;> simp [row, hs, mass]
  rw [hsplit, hsplit (fun s => g s = true)]
  have hpoint (s : P) :
      (if s ∈ cells L B g τ γ then 0 else mass L s) ≤
        (if g s then 0 else mass L s) + γ +
        ((if RowBound L (B true) τ s then 0 else mass L s) +
        (if RowBound L (B false) τ s then 0 else mass L s)) := by
    have := mass_nonneg L s
    simp only [mem_cells, Bool.forall_bool]
    split_ifs <;> grind
  have hs := sum_le_sum (s := univ) (fun s _ => hpoint s)
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hs
  linarith [hr.bad_mass true hτ, hr.bad_mass false hτ]

end SC.Fixed.Energy
