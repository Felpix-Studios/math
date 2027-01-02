import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Maximum sphericity of a graph on a given number of vertices

These definitions and claims import only Mathlib. Sites are distinct.
The usual convention puts an edge of length one on the short side.
We also state the version with both inequalities strict.
-/

noncomputable section
namespace EndStatement
open scoped RealInnerProductSpace

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def Represents {V : Type} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ x : V → Space d, Function.Injective x ∧
    ∀ i j, i ≠ j → (G.Adj i j ↔ dist (x i) (x j) ≤ 1)

def Strict {V : Type} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ x : V → Space d, Function.Injective x ∧
    ∀ i j, i ≠ j → (G.Adj i j → dist (x i) (x j) < 1) ∧
      (¬ G.Adj i j → 1 < dist (x i) (x j))

/-- Our theorem also proves that the set of dimensions has a least element. -/
def sphericity {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {d : ℕ | Represents G d}

def bound (N : ℕ) : ℕ := N - (N+5)/4

abbrev biclique (p q : ℕ) := completeBipartiteGraph (Fin p) (Fin q)

def Maximum : Prop :=
  ∀ N : ℕ, 2 ≤ N →
    IsGreatest (Set.range (fun G : SimpleGraph (Fin N) => sphericity G)) (bound N)

def Balanced : Prop :=
  ∀ N : ℕ, 2 ≤ N →
    sphericity (biclique (N/2) ((N+1)/2)) = bound N

def Universal : Prop :=
  ∀ N : ℕ, 2 ≤ N → IsLeast {d : ℕ | ∀ G : SimpleGraph (Fin N), Strict G d} (bound N)

def Code {d : ℕ} {ι : Type} (x : ι → Space d) (s : ℝ) : Prop :=
  (∀ i, ⟪x i,x i⟫ = 1) ∧ ∀ i j, i ≠ j → ⟪x i,x j⟫ ≤ s

def OddBound : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ x : Fin (2*d+1) → Space d, (∀ i, ⟪x i,x i⟫ = 1) →
    ∃ i j, i ≠ j ∧ 1 / ((2*d+1:ℕ):ℝ) < ⟪x i,x j⟫

/-- The normal-sphere conclusion for one ordering of the two parts. -/
def Projection (p q D : ℕ) : Prop :=
  ∃ x : Fin q → Space (D+1-p), (∀ i, ⟪x i,x i⟫ = 1) ∧
    ∀ i j, i ≠ j → ⟪x i,x j⟫ < 1 / ((p:ℝ)+1)

end EndStatement
