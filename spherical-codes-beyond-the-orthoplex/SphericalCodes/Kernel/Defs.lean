import Mathlib

/-!
# Operators for the limit problem

We work on the real unit interval. A pointwise upper bound is expressed
by integrating against arbitrary pairs of nonnegative test functions.
This makes the inequality insensitive to representatives on null sets.
The positive trace is the supremum over all finite orthonormal systems.
-/

noncomputable section
namespace SC.Kernel
open MeasureTheory Set Module ContinuousLinearMap Filter
open scoped RealInnerProductSpace Topology

def μ : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure μ where
  measure_univ := by simp [μ,Real.volume_Ioc]

abbrev H := Lp ℝ 2 μ
abbrev Op := H →L[ℝ] H
abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℝ

def one : H := Lp.const 2 μ 1
def J : Op := InnerProductSpace.rankOne ℝ one one

def Upper (B : Op) (c : ℝ) : Prop :=
  ∀ f g : H, 0 ≤ f → 0 ≤ g → ⟪f,B g⟫ ≤ c * ⟪f,one⟫ * ⟪g,one⟫

def Bound (B : Op) (c : ℝ) : Prop := Upper B c ∧ Upper (-B) c
def Bounded (B : Op) : Prop := ∃ c : ℝ, 0 ≤ c ∧ Bound B c

def traces (B : Op) : Set ℝ :=
  {s | ∃ (n : ℕ) (u : Fin n → H), Orthonormal ℝ u ∧ s = ∑ i, ⟪u i,B (u i)⟫}

def tr (B : Op) : ℝ := sSup (traces B)
def HS (B : Op) : Prop := BddAbove (traces (B * star B))
def hsSq (B : Op) : ℝ := tr (B * star B)
def hs (B : Op) : ℝ := Real.sqrt (hsSq B)
def pairing (B C : Op) : ℝ := (hsSq B + hsSq C - hsSq (B-C))/2

def Strong (B : ℕ → Op) (C : Op) : Prop :=
  Tendsto (fun n => hs (B n - C)) atTop (𝓝 0)
def Weak (B : ℕ → Op) (C : Op) : Prop :=
  ∀ F : Op, HS F → Tendsto (fun n => pairing (B n) F) atTop (𝓝 (pairing C F))

def rank (B : Op) : ℕ := finrank ℝ (LinearMap.range B.toLinearMap)
def FinRank (B : Op) : Prop := FiniteDimensional ℝ (LinearMap.range B.toLinearMap)

/-- The projection and the inverse of T on its orthogonal complement. -/
structure Inverse (T P Q : Op) : Prop where
  pstar : star P = P
  qstar : star Q = Q
  pp : P * P = P
  tp : T * P = 0
  pt : P * T = 0
  qp : Q * P = 0
  pq : P * Q = 0
  tq : T * Q = 1 - P
  qt : Q * T = 1 - P

structure Schur (h : ℕ) (D A K P Q : Op) : Prop where
  pos : (1-D).IsPositive
  inv : Inverse (1-D) P Q
  pfin : FinRank P
  nullity : h ≤ rank P
  ap : A * P = 0
  residual : (K - A * Q * star A).IsPositive
  ffin : FinRank (K - A * Q * star A)
  deficit : rank (K - A * Q * star A) ≤ rank P - h

structure Admissible (h : ℕ) (c : ℝ) (D A K : Op) : Prop where
  bdD : Bounded D
  bdA : Bounded A
  bdK : Bounded K
  symD : star D = D
  symK : star K = K
  schur : ∃ P Q, Schur h D A K P Q
  signed : ∀ σ τ : ℝ, |σ| = 1 → |τ| = 1 →
    Upper (K + σ • star A + τ • A - (σ*τ) • D) c

def ind (a b : ℝ) : H :=
  indicatorConstLp 2 measurableSet_Ioc (measure_ne_top μ (Ioc a b)) (1:ℝ)

def e (m : ℕ) (i : Fin m) : H :=
  Real.sqrt m • ind ((i:ℝ)/m) (((i:ℝ)+1)/m)

def embed (m : ℕ) : E m →L[ℝ] H :=
  ∑ i, InnerProductSpace.rankOne ℝ (e m i) (EuclideanSpace.single i 1)

def P (m : ℕ) : Op := embed m ∘L (embed m).adjoint

def lift {m : ℕ} (B : Mat m) : Op :=
  embed m ∘L (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin m) B) ∘L (embed m).adjoint

def compress (m : ℕ) (B : Op) : Mat m :=
  Matrix.of fun i j => ⟪e m i, B (e m j)⟫

end SC.Kernel
