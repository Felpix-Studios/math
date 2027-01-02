import SphericalCodes.Constructions.Paley
import SphericalCodes.Constructions.Realize
import SphericalCodes.Reciprocal.Blocks

/-!
# The Petersen code

Index a simplex edge by its center in ℤ/5ℤ and by the pair of opposite
offsets from that center. Offsets ±1 and ±2 give the two five-cycles.
-/

noncomputable section
namespace SC.Spectral.Petersen
open EndStatement Constructions Matrix
open scoped RealInnerProductSpace

abbrev V := ZMod 5
abbrev Label := V ⊕ V

def left : Label → V := Sum.elim (· - 1) (· - 2)
def right : Label → V := Sum.elim (· + 1) (· + 2)
def edge (p : Label) : Finset V := {left p, right p}

theorem enumeration :
    (∀ p, left p ≠ right p) ∧ (∀ p q, edge p = edge q → p = q) ∧
    ∀ a b : V, a ≠ b → ∃ p, edge p = {a,b} := by decide

theorem matching : ∀ i j : V, Disjoint (edge (.inl i)) (edge (.inr j)) ↔ i = j := by
  decide

theorem cycles :
    (∀ i j : V, Disjoint (edge (.inl i)) (edge (.inl j)) ↔ (i-j)^2 = 1) ∧
    (∀ i j : V, Disjoint (edge (.inr i)) (edge (.inr j)) ↔
      i ≠ j ∧ (i-j)^2 ≠ 1) := by decide

def Simplex (y : V → Space 4) : Prop :=
  ∀ i j, ⟪y i,y j⟫ = if i = j then 1 else -1/4

theorem simplex : ∃ y, Simplex y := by
  have h : Fintype.card V = 4 + 1 := ZMod.card 5
  obtain ⟨y,hy⟩ := realize_centered h
    (Reciprocal.proj_psd.smul (by norm_num : (0:ℝ) ≤ 5/4)) (by
      intro i
      simp only [Matrix.smul_apply,smul_eq_mul,← Finset.mul_sum,Reciprocal.proj_sum,mul_zero])
  refine ⟨y,fun i j => ?_⟩
  rw [hy]
  by_cases hij : i = j <;> norm_num [proj,Matrix.one_apply,hij,h]

/-- Normalizing the sum of the endpoints is equivalent to normalizing their midpoint. -/
def point (y : V → Space 4) (p : Label) : Space 4 :=
  Real.sqrt (2/3) • (y (left p) + y (right p))

private def hit (i j : V) : ℕ := if i = j then 1 else 0

private lemma hits : ∀ p q : Label,
    hit (left p) (left q) + hit (left p) (right q) +
    hit (right p) (left q) + hit (right p) (right q) =
    if p = q then 2 else if Disjoint (edge p) (edge q) then 0 else 1 := by decide

theorem products {y : V → Space 4} (h : Simplex y) (p q : Label) :
    ⟪point y p, point y q⟫ =
      if p = q then 1 else if Disjoint (edge p) (edge q) then -2/3 else 1/6 := by
  have hg (i j : V) : ⟪y i,y j⟫ = (5 * (hit i j:ℝ) - 1)/4 := by
    rw [h,hit]
    split <;> norm_num
  rw [point,point,real_inner_smul_left,real_inner_smul_right,← mul_assoc,
    Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2/3)]
  simp only [inner_add_left,inner_add_right,hg]
  have he := congrArg Nat.cast (α := ℕ) (β := ℝ) (hits p q)
  split_ifs at he ⊢ <;> push_cast at he <;> linarith only [he]

theorem code {y : V → Space 4} (h : Simplex y) : Code (point y) (1/6) := by
  constructor
  · intro p
    rw [products h,if_pos rfl]
  intro p q hpq
  rw [products h,if_neg hpq]
  split <;> norm_num

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma char {i j : V} (h : i ≠ j) :
    charMatrix V i j = if (i-j)^2 = 1 then 1 else -1 := by
  have hc : ringChar V ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  simp only [charMatrix,of_apply,quadraticChar_eq_pow_of_char_ne_two hc
    (sub_ne_zero.mpr h),show Fintype.card V / 2 = 2 by rw [ZMod.card]]
  split <;> norm_num

theorem gram {y : V → Space 4} (h : Simplex y) :
    StochasticPair (paley (charMatrix V)) (paley (-charMatrix V)) ∧
    EqualityGram (fun i => point y (.inl i)) (fun i => point y (.inr i))
      (paley (charMatrix V)) (paley (-charMatrix V)) := by
  have hc : Fintype.card V = 5 := ZMod.card 5
  refine ⟨paley_pair (by rw [hc]),?_,?_,?_⟩
  · intro i j
    simp only [products h,Sum.inl.injEq,cycles.1]
    by_cases hij : i = j
    · subst j; norm_num [paley,hc]
    · by_cases hd : (i-j)^2 = 1 <;> norm_num [paley,Matrix.one_apply,hij,char hij,hd,hc]
  · intro i j
    simp only [products h,Sum.inr.injEq,cycles.2]
    by_cases hij : i = j
    · subst j; norm_num [paley,hc]
    · by_cases hd : (i-j)^2 = 1 <;> norm_num [paley,Matrix.one_apply,hij,char hij,hd,hc]
  · intro i j
    simp only [products h,Sum.inl_ne_inr,↓reduceIte,matching,hc]
    split <;> norm_num

end SC.Spectral.Petersen
