import Mathlib.Algebra.IsPrimePow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.LinearAlgebra.Matrix.Circulant

/-!
# Spherical codes beyond the orthoplex

We label the points. The ceiling controls the signed inner products of
different labels, with no symmetry or distinctness assumption. The
definitions and statements in this file depend only on Mathlib.
-/

noncomputable section
namespace EndStatement
open Filter Asymptotics
open scoped RealInnerProductSpace

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def Code {d : ℕ} {ι : Type} (x : ι → Space d) (s : ℝ) : Prop :=
  (∀ i, ⟪x i, x i⟫ = 1) ∧ ∀ i j, i ≠ j → ⟪x i, x j⟫ ≤ s

def Feasible (d n : ℕ) (s : ℝ) : Prop :=
  ∃ x : Fin n → Space d, Code x s

def ρ (d n : ℕ) : ℝ := sInf {s | Feasible d n s}

/-- Two symmetric stochastic matrices with complementary positive forms
on the zero-sum subspace. -/
structure StochasticPair {ι : Type} [Fintype ι] [DecidableEq ι]
    (C D : Matrix ι ι ℝ) : Prop where
  hCsym : C.IsSymm
  hDsym : D.IsSymm
  hCnonneg : ∀ i j, 0 ≤ C i j
  hDnonneg : ∀ i j, 0 ≤ D i j
  hCdiag : ∀ i, C i i = 0
  hDdiag : ∀ i, D i i = 0
  hCrow : ∀ i, ∑ j, C i j = 1
  hDrow : ∀ i, ∑ j, D i j = 1
  hCD : C * D + C * D = C + D
  hDC : D * C + D * C = C + D
  hpos : ∀ v : ι → ℝ, (∑ i, v i) = 0 → v ≠ 0 →
    0 < dotProduct v ((1 - (2 : ℝ) • C).mulVec v)

/-- The two diagonal blocks and the cross block in Theorem 3.1. -/
def EqualityGram {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (X Y : ι → Space d) (C D : Matrix ι ι ℝ) : Prop :=
  let m : ℝ := Fintype.card ι
  let ω := m / (m+1)
  (∀ i j, ⟪X i, X j⟫ = ω * ((if i = j then 1 else 0) + 1/m - 2 * C i j)) ∧
  (∀ i j, ⟪Y i, Y j⟫ = ω * ((if i = j then 1 else 0) + 1/m - 2 * D i j)) ∧
  (∀ i j, ⟪X i, Y j⟫ = ω * (1/m - (if i = j then 1 else 0)))

/-- An intrinsic isometry criterion for labelled spherical codes. -/
def Congruent {d n : ℕ} (X Y : Fin n → Space d) : Prop :=
  ∃ e : Equiv.Perm (Fin n), ∀ i j, ⟪X i, X j⟫ = ⟪Y (e i), Y (e j)⟫

def Many (N d : ℕ) : Prop :=
  ∃ X : Fin N → Fin (2*d+2) → Space d,
    (∀ a, Code (X a) (1 / ((d:ℝ)+2))) ∧
    ∀ a b, a ≠ b → ¬ Congruent (X a) (X b)

open scoped Classical in
def DensityOne (P : ℕ → Prop) : Prop :=
  ∀ a b : ℕ, 0 < b → Tendsto
    (fun n : ℕ => (((Finset.range n).filter fun j => P (a+b*j)).card : ℝ) / n)
    atTop (nhds 1)

/-- The four assertions of Theorem 1.1. -/
def TwoExtraLower : Prop :=
  ∀ d : ℕ, 10^6 ≤ d → 1 / ((d:ℝ)+2) ≤ ρ d (2*d+2)

def ExactOrders : Prop :=
  ∀ d q : ℕ, 10^6 ≤ d → IsPrimePow q → q % 4 = 1 → q ∣ d+1 →
    ρ d (2*d+2) = 1 / ((d:ℝ)+2)

def Multiplicity : Prop :=
  ∀ N : ℕ, 0 < N → DensityOne fun d => 10^6 ≤ d ∧ Many N d

def AllOrders : Prop :=
  (fun d : ℕ => ρ d (2*d+2) - 1 / ((d:ℝ)+2)) =O[atTop]
    (fun d : ℕ => Real.sqrt (Real.log d) / (d:ℝ)^((7:ℝ)/2))

def PairedLimits : Prop :=
  ∃ κ : ℕ → ℝ, κ 1 = 1 ∧ (∀ h : ℕ, 2 ≤ h → Real.sqrt h < κ h) ∧
    (κ ~[atTop] fun h : ℕ => Real.sqrt h) ∧
    ∀ h : ℕ, 1 ≤ h →
      Tendsto (fun d : ℕ => (d:ℝ) * ρ d (2*d+2*h-1)) atTop (nhds (κ h)) ∧
      Tendsto (fun d : ℕ => (d:ℝ) * ρ d (2*d+2*h)) atTop (nhds (κ h))

def PhaseTransition : Prop :=
  ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
    (fun d => (k d : ℝ)) =o[atTop] (fun d : ℕ => (d:ℝ)^((3:ℝ)/4)) →
    (fun d : ℕ => ρ d (2*d+k d)) ~[atTop]
      fun d : ℕ => min (Real.sqrt ((k d:ℝ)/2) / d) (1 / (2*(d:ℝ)^((3:ℝ)/4)))

def UniformOrder : Prop :=
  ∀ γ Γ : ℝ, 0 < γ → 0 < Γ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ d : ℕ in atTop, ∀ k : ℕ,
      γ * Real.sqrt d ≤ k → (k:ℝ) ≤ Γ * (d:ℝ)^((3:ℝ)/4) →
      c ≤ (d:ℝ)^((3:ℝ)/4) * ρ d (2*d+k) ∧ (d:ℝ)^((3:ℝ)/4) * ρ d (2*d+k) ≤ C

end EndStatement
