import Mathlib

/-!
# Finite approximations to the paired limit problem

The rows come in pairs. Subtracting the signed identity from their Gram
matrix leaves the four expressions of Section 6. The approximating arrays
allow a small diagonal error and an upper bound involving row weights.
-/

noncomputable section
open scoped RealInnerProductSpace Classical
open Module
namespace SC.Fixed

def sign (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma sign_sq (b : Bool) : sign b * sign b = 1 := by
  cases b <;> norm_num [sign]

/-- Data obtained by pairing and projecting, before compression. -/
structure Approx (h : ℕ) (c C ε : ℝ) where
  m : ℕ
  mpos : 0 < m
  d : ℕ
  dim : d + h ≤ m
  x : Fin m → Bool → EuclideanSpace ℝ (Fin d)
  t : Fin m → ℝ
  tge : ∀ i, 1 ≤ t i
  tbound : ∑ i, (t i - 1)^2 ≤ ε * m
  e : Fin m → ℝ
  enonneg : ∀ i, 0 ≤ e i
  emax : ∀ i, e i ≤ ε
  etotal : ∑ i, e i ≤ C
  diag : ∀ i a b, |⟪x i a, x i b⟫ - sign a * sign b| ≤ e i
  offdiag : ∀ i j, i ≠ j → ∀ a b, ⟪x i a, x j b⟫ ≤ c / m * t i * t j

/-- A finite probability space of mass at most one with one pair of
vectors per atom. The four signed bounds include all diagonal entries. -/
structure Table (h : ℕ) (c : ℝ) where
  I : Type
  [ft : Fintype I]
  V : Type
  [ng : NormedAddCommGroup V]
  [ip : InnerProductSpace ℝ V]
  [fd : FiniteDimensional ℝ V]
  dim : finrank ℝ V + h ≤ Fintype.card I
  p : I → ℝ
  pos : ∀ i, 0 < p i
  mass : ∑ i, p i ≤ 1
  x : I → Bool → V
  bound : ∀ i j a b, ⟪x i a, x j b⟫ ≤ c + if i = j then sign a * sign b / p i else 0

attribute [instance] Table.ft Table.ng Table.ip Table.fd

end SC.Fixed
