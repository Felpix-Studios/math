import EndStatement

/-!
# Statements from the paper

The main results use the signed optimum of EndStatement. In the
classification, the permutation acts on the actual input labels. In
particular no antipodal structure is assumed. The public statements
use only the data defined here, EndStatement and Mathlib. For Sections
6 and 7 the kernels live on the unit square with Lebesgue measure.
-/

noncomputable section
namespace PaperStatements
open EndStatement Filter Asymptotics
open scoped RealInnerProductSpace

/-! ## Section 1. The direct problem -/

def Theorem_1_1 : Prop := TwoExtraLower ∧ ExactOrders ∧ Multiplicity ∧ AllOrders

/-- A refinement of the all-orders estimate in Theorem 1.1. -/
def AllOrdersNoLog : Prop :=
  (fun d : ℕ => ρ d (2*d+2) - 1 / ((d:ℝ)+2)) =O[atTop]
    (fun d : ℕ => 1 / (d:ℝ)^((7:ℝ)/2))

def Theorem_1_2 : Prop := PairedLimits

def Theorem_1_3 : Prop := PhaseTransition ∧ UniformOrder

/-- The combined formula with the fixed constants defined by the even limits. -/
def Corollary_1_4 : Prop :=
  ∀ κ : ℕ → ℝ,
    (∀ h : ℕ, 1 ≤ h → Tendsto (fun d : ℕ => (d:ℝ)*ρ d (2*d+2*h)) atTop (nhds (κ h))) →
    ∀ k : ℕ → ℕ, (∀ d, 0 < k d) →
    (fun d => (k d : ℝ)) =o[atTop] (fun d : ℕ => (d:ℝ)^((3:ℝ)/4)) →
    (fun d : ℕ => (d:ℝ)*ρ d (2*d+k d)) ~[atTop]
      fun d : ℕ => min (κ ((k d+1)/2)) ((d:ℝ)^((1:ℝ)/4) / 2)

/-! ## Section 3. Equality and stability -/

abbrev Order (d : ℕ) := Fin (d+1)
abbrev Labelling (d : ℕ) := (Order d ⊕ Order d) ≃ Fin (2*d+2)

def Necessity : Prop :=
  ∀ d : ℕ, 10^6 ≤ d → ∀ x : Fin (2*d+2) → Space d, Code x (1/((d:ℝ)+2)) →
    ∃ (e : Labelling d) (C D : Matrix (Order d) (Order d) ℝ), StochasticPair C D ∧
      EqualityGram (fun i => x (e (.inl i))) (fun i => x (e (.inr i))) C D

def Converse : Prop :=
  ∀ d : ℕ, ∀ C D : Matrix (Order d) (Order d) ℝ, StochasticPair C D →
    ∃ X Y : Order d → Space d, EqualityGram X Y C D ∧
      Code (Sum.elim X Y) (1 / ((d:ℝ)+2)) ∧
      ∃ i j : Order d, i ≠ j ∧ ⟪X i, Y j⟫ = 1 / ((d:ℝ)+2)

def SupportUniqueness : Prop :=
  ∀ m : ℕ, ∀ C D C' D' : Matrix (Fin m) (Fin m) ℝ,
    StochasticPair C D → StochasticPair C' D' →
    (∀ i j, C i j = 0 ↔ C' i j = 0) → C = C' ∧ D = D'

def FiniteGrams : Prop :=
  ∀ d : ℕ, 10^6 ≤ d →
    Set.Finite {G : Fin (2*d+2) → Fin (2*d+2) → ℝ |
      ∃ x : Fin (2*d+2) → Space d, Code x (1/((d:ℝ)+2)) ∧ ∀ i j, G i j = ⟪x i,x j⟫}

def Theorem_3_1 : Prop := Necessity ∧ Converse ∧ SupportUniqueness ∧ FiniteGrams

def Proposition_3_4 : Prop :=
  ∀ d : ℕ, 10^6 ≤ d → ∀ x : Fin (2*d+2) → Space d, Code x (1/((d:ℝ)+2)) →
    ∃ e : Labelling d,
      (∀ i, 1 + ⟪x (e (.inl i)), x (e (.inr i))⟫ < 512 * (1/((d:ℝ)+2))) ∧
      (∑ i, (1 + ⟪x (e (.inl i)), x (e (.inr i))⟫)) ≤ 38

/-- Quantitative stability. The same constant works for all three bounds. -/
def Stability : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 10^15 ≤ d → ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 / 10^15 / ((d:ℝ)+1) →
    ∀ x : Fin (2*d+2) → Space d, Code x (1 / ((d:ℝ)+2) + τ) →
    ∃ e : Labelling d,
      let m : ℝ := d + 1
      let s := 1 / ((d:ℝ)+2)
      let Δ := fun i => (1 + ⟪x (e (.inl i)),x (e (.inr i))⟫) / 2 - s
      (∀ i, Δ i ≤ C * τ) ∧
      (∑ i, |Δ i|) ≤ (1/2 + C / m) * (m*d*τ) ∧
      (∑ i, ∑ j, |⟪x (e (.inl i)), x (e (.inr j))⟫ - s +
        (if i = j then m*s else 0)|) ≤ C * m^2 * τ

/-- No coefficient tending to a value below one half works in the total
defect estimate, even if the matching can be chosen after seeing the code. -/
def SharpStability : Prop :=
  ∀ {a : ℕ → ℝ} {c ε : ℝ}, Tendsto a atTop (nhds c) → c < 1/2 → 0 < ε →
    ∀ᶠ d : ℕ in atTop, ∃ (τ : ℝ) (x : Fin (2*d+2) → Space d),
      0 < τ ∧ τ ≤ ε / ((d:ℝ)+1) ∧ Code x (1/((d:ℝ)+2) + τ) ∧
      ∀ f : Labelling d, a d * (((d:ℝ)+1)*d*τ) <
        ∑ i, |(1 + ⟪x (f (.inl i)),x (f (.inr i))⟫)/2 - 1/((d:ℝ)+2)|

end PaperStatements

/-! ## Section 4. The reciprocal construction and the coloring test -/

namespace PaperStatements
open EndStatement
open scoped RealInnerProductSpace MatrixOrder Matrix.Norms.Frobenius

namespace Finite
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The positive square root correction for a real symmetric matrix. -/
def H (V : Matrix ι ι ℝ) := CFC.sqrt (1 + V^2) - 1

def S (V : Matrix ι ι ℝ) :=
  Matrix.of fun i j => 2 / (Fintype.card ι : ℝ) - H V i j

def block (V : Matrix ι ι ℝ) :=
  let P : Matrix ι ι ℝ := 1 - Matrix.of fun _ _ => (Fintype.card ι : ℝ)⁻¹
  Matrix.fromBlocks (P + H V - V) (-P) (-P) (P + H V + V)

def Eligible (V : Matrix ι ι ℝ) (a : ℝ) : Prop :=
  V.IsSymm ∧ (∀ i, V i i = 0) ∧ (∀ i, ∑ j, V i j = 0) ∧
    (∀ i, H V i i = a) ∧ (∀ i j, i ≠ j → H V i j + |V i j| ≤ 2 / (Fintype.card ι : ℝ))

def step (E V : Matrix ι ι ℝ) := Matrix.of fun i j => E i j * S V i j

def Supports (E C D : Matrix ι ι ℝ) : Prop :=
  (∀ i j, C i j ≠ 0 → E i j = 1) ∧ (∀ i j, D i j ≠ 0 → E i j = -1)

end Finite

/-- The two copies of the index set give 2m labels in dimension m − 1.
Every unmatched cross entry attains the ceiling. -/
def Proposition_4_1 : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ),
    2 ≤ Fintype.card ι → Fintype.card ι = d+1 →
    let m : ℝ := Fintype.card ι
    (∀ (V : Matrix ι ι ℝ) (a : ℝ), Finite.Eligible V a →
      a ≤ 2/m ∧ ∃ X Y : ι → Space d,
        Matrix.gram ℝ (Sum.elim X Y) = (1 / (1 - 1/m + a)) • Finite.block V ∧
        Code (Sum.elim X Y) (1 / (m - 1 + m*a)) ∧
        (∀ i j, i ≠ j → ⟪X i,Y j⟫ = 1 / (m - 1 + m*a)) ∧
        (a = 2/m ↔ ∃ C D, StochasticPair C D ∧ V = C-D ∧
          C+D = Finite.S V ∧ EqualityGram X Y C D)) ∧
    (∀ C D : Matrix ι ι ℝ, StochasticPair C D →
      Finite.Eligible (C-D) (2/m) ∧ C+D = Finite.S (C-D))

/-- The defect estimate and the Frobenius error hold for the same matching. -/
def Corollary_4_2 : Prop :=
  ∀ d : ℕ, 10^15 ≤ d →
    let m : ℝ := d+1
    let s := 1 / ((d:ℝ)+2)
    ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 / 10^15 / m →
    ∀ x : Fin (2*d+2) → Space d, Code x (s+τ) →
    ∃ (e : Labelling d) (V : Matrix (Order d) (Order d) ℝ),
      V.IsSymm ∧ (∀ i, ∑ j, V i j = 0) ∧ (∀ i j, |V i j| ≤ 17600/m) ∧
      (∑ i, |(1 + ⟪x (e (.inl i)),x (e (.inr i))⟫)/2 - s|) ≤
        (1/2 + 2000000000/m) * (m*d*τ) ∧
      ‖Matrix.gram ℝ (x ∘ e) - (1-s) • Finite.block V‖ ≤
        219000 * min (m^2*τ) (Real.sqrt (m*τ))

/-- The symmetric fixed point is unique before any row-sum condition is imposed. -/
def Proposition_4_3 : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℝ),
    2 ≤ Fintype.card ι → E.IsSymm → (∀ i, E i i = 0) →
    (∀ i j, i ≠ j → E i j = 1 ∨ E i j = -1) →
    (∃! V : Matrix ι ι ℝ, V.IsSymm ∧ V = Finite.step E V) ∧
    ∀ V : Matrix ι ι ℝ, V.IsSymm → V = Finite.step E V →
      ((∀ i, ∑ j, V i j = 0) ↔ ∃ C D, StochasticPair C D ∧ Finite.Supports E C D) ∧
      (∀ C D, StochasticPair C D → Finite.Supports E C D →
        C = (1/2:ℝ) • (Finite.S V + V) ∧ D = (1/2:ℝ) • (Finite.S V - V))

end PaperStatements

/-! ## The finite data for Sections 5–7

A pairing retains all the original labels. The projection includes the
selected exceptional directions and the quantitative bounds of Lemma 5.1.
Their definitions are shared with the proof modules.
-/
namespace SC
open EndStatement Finset
open scoped RealInnerProductSpace

variable {d n m b : ℕ} {s δ : ℝ} {x : Fin n → Space d}

/-- Minimum defect in a row. Allowing the diagonal is harmless. -/
def defect (x : Fin n → Space d) (i : Fin n) : ℝ :=
  univ.inf' ⟨i, mem_univ _⟩ (fun j => 1 + ⟪x i, x j⟫)

structure Pairing (x : Fin n → Space d) (δ : ℝ) (m b : ℕ) where
  e : ((Fin m ⊕ Fin m) ⊕ Fin b) ≃ Fin n
  close : ∀ i, 1 + ⟪x (e (.inl (.inl i))), x (e (.inl (.inr i)))⟫ ≤ δ
  far : ∀ i, δ < defect x (e (.inr i))
  left_min : ∀ i, defect x (e (.inl (.inl i))) =
    1 + ⟪x (e (.inl (.inl i))), x (e (.inl (.inr i)))⟫
  right_min : ∀ i, defect x (e (.inl (.inr i))) =
    1 + ⟪x (e (.inl (.inl i))), x (e (.inl (.inr i)))⟫

namespace Pairing

variable (P : Pairing x δ m b)

def X (i : Fin m) := x (P.e (.inl (.inl i)))
def Y (i : Fin m) := x (P.e (.inl (.inr i)))
def Z (i : Fin b) := x (P.e (.inr i))
def U (i : Fin m) := (2:ℝ)⁻¹ • (P.X i + P.Y i)
def W (i : Fin m) := (2:ℝ)⁻¹ • (P.X i - P.Y i)
def endpoint (i : Fin m) (a : Bool) := if a then P.X i else P.Y i

end Pairing

structure Projected (P : Pairing x δ m b) (s : ℝ) where
  R : Submodule ℝ (Space d)
  dim : Module.finrank ℝ R = (b+1)/2
  M : ℝ
  Mnn : 0 ≤ M
  Mle : M ≤ 10*b
  v : Space d
  vmem : v ∈ R
  vnorm : ‖v‖^2 = M + s*M^2
  vle : ‖v‖^2 ≤ 10*b
  t : Fin m → ℝ
  tge : ∀ i, 1 ≤ t i
  teq : ∀ i, t i = (1 + 2*s*M) - 2 * ⟪v, P.U i⟫
  offdiag : ∀ i j, i ≠ j → ∀ a a' : Bool,
    ⟪P.endpoint i a - R.starProjection (P.endpoint i a),
     P.endpoint j a' - R.starProjection (P.endpoint j a')⟫ ≤ s*t i*t j
  loss : ∀ i, ‖R.starProjection (P.W i)‖^2 ≤ 100 * (‖P.U i‖^2 + b*s^2)
  selected : ∃ e : Fin ((b+1)/2) ↪ Fin b, R = Submodule.span ℝ (Set.range (P.Z ∘ e))

namespace Limit

/-- The enclosure uses the unmodified projected blocks. -/
structure Sample (k : ℕ) where
  d : ℕ
  s : ℝ
  x : Fin (2*d+k) → Space d
  code : Code x s
  m : ℕ
  b : ℕ
  p : Pairing x (Real.sqrt d)⁻¹ m b
  Y : Projected p s

end Limit
end SC

namespace PaperStatements
open EndStatement Filter Asymptotics
open scoped RealInnerProductSpace

/-- The projection carries the numerical bounds as fields. -/
def Lemma_5_1 : Prop :=
  ∀ {d n m b : ℕ} {s δ : ℝ} {x : Fin n → Space d} (P : SC.Pairing x δ m b),
    Code x s → 0 < s → s ≤ 0.01 → b*s ≤ 0.01 →
    ∃ (Z : SC.Projected P s) (e : Fin ((b+1)/2) ↪ Fin b),
      Z.R = Submodule.span ℝ (Set.range (P.Z ∘ e))

/-! ## Section 6. Admissible kernels and their limits -/

namespace Interval
open MeasureTheory Module

abbrev measure : Measure ℝ := volume.restrict (Set.Ioc 0 1)
abbrev Functions := Lp ℝ 2 measure
abbrev Square := Lp ℝ 2 (measure.prod measure)
abbrev Operator := Functions →L[ℝ] Functions

/-- An actual integral operator on the unit interval. -/
def Acts (B : Operator) (b : Square) : Prop :=
  ∀ g : Functions, ∀ᵐ x ∂measure, B g x = ∫ y, g y * b (x,y) ∂measure

def Bounded (b : Square) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ z ∂measure.prod measure, |b z| ≤ C

/-- For positive T these are the equations for the inverse off its nullspace,
extended by zero on the nullspace. -/
def Pseudoinverse (T Q : Operator) : Prop :=
  star Q = Q ∧ T * Q = Q * T ∧ T * Q * T = T ∧ Q * T * Q = Q

/-- All four inequalities hold off a common null set. The dimension
estimate uses the actual nullspace of I − D and the range of the residual. -/
def Admissible (h : ℕ) (c : ℝ) (d a k : Square) : Prop :=
  Bounded d ∧ Bounded a ∧ Bounded k ∧
    (∀ᵐ z ∂measure.prod measure, d z = d z.swap) ∧
    (∀ᵐ z ∂measure.prod measure, k z = k z.swap) ∧
    (∀ᵐ z ∂measure.prod measure, ∀ σ τ : ℝ, |σ| = 1 → |τ| = 1 →
      k z + σ * a z.swap + τ * a z - (σ*τ) * d z ≤ c) ∧
    ∃ D A K Q : Operator, Acts D d ∧ Acts A a ∧ Acts K k ∧
      let T := 1-D
      let F := K - A * Q * star A
      T.IsPositive ∧ Pseudoinverse T Q ∧
      (∀ f : Functions, T f = 0 → A f = 0) ∧ F.IsPositive ∧
      FiniteDimensional ℝ (LinearMap.ker T.toLinearMap) ∧
      FiniteDimensional ℝ (LinearMap.range F.toLinearMap) ∧
      finrank ℝ (LinearMap.range F.toLinearMap) + h ≤ finrank ℝ (LinearMap.ker T.toLinearMap)

def FeasibleCost (h : ℕ) (c : ℝ) : Prop := ∃ d a k, Admissible h c d a k

/-- Operator norm convergence for the integral operators of the kernels. -/
def OperatorLimit (x : ℕ → Square) (b : Square) : Prop :=
  ∃ (T : ℕ → Operator) (B : Operator), (∀ n, Acts (T n) (x n)) ∧ Acts B b ∧
    Tendsto T atTop (nhds B)

def WeakLimit (x : ℕ → Square) (b : Square) : Prop :=
  ∀ z : Square, Tendsto (fun n => ⟪x n,z⟫) atTop (nhds ⟪b,z⟫)

/-- The trace of a positive kernel, via its finite orthonormal systems. -/
def traceSet (b : Square) : Set ℝ :=
  {s | ∃ T : Operator, Acts T b ∧ ∃ (n : ℕ) (u : Fin n → Functions),
    Orthonormal ℝ u ∧ s = ∑ i, ⟪u i,T (u i)⟫}

def trace (b : Square) := sSup (traceSet b)

def OnCell {m : ℕ} (w : Square) (i j : Fin m) (c : ℝ) : Prop :=
  ∀ᵐ z ∂measure.prod measure,
    z.1 ∈ Set.Ioc ((i:ℝ)/m) (((i:ℝ)+1)/m) →
    z.2 ∈ Set.Ioc ((j:ℝ)/m) (((j:ℝ)+1)/m) → w z = c

end Interval

/-- A single real number attains the kernel minimum and is the limit of
both adjacent excesses. All terms are defined without the proof library. -/
def Theorem_6_1_minimum : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∃ c : ℝ, IsLeast {t : ℝ | Interval.FeasibleCost h t} c ∧
    Tendsto (fun d : ℕ => (d:ℝ)*ρ d (2*d+2*h-1)) atTop (nhds c) ∧
    Tendsto (fun d : ℕ => (d:ℝ)*ρ d (2*d+2*h)) atTop (nhds c)

namespace Interval
open SC.Limit (Sample)

/-- The three kernels on the same equal partition, using one permutation
of the pairs. With no pairs all three kernels vanish. -/
def Grid {k : ℕ} (Z : SC.Limit.Sample k) (p : Equiv.Perm (Fin Z.m)) (D A K : Square) : Prop :=
  (Z.m = 0 → D = 0 ∧ A = 0 ∧ K = 0) ∧
  let u (i : Fin Z.m) := Z.Y.Rᗮ.starProjection (Z.p.U (p i))
  let w (i : Fin Z.m) := Z.Y.Rᗮ.starProjection (Z.p.W (p i))
  ∀ i j : Fin Z.m,
    OnCell D i j (Z.m * ((if i = j then 1 else 0) - ⟪w i,w j⟫)) ∧
    OnCell A i j (Z.m * ⟪u i,w j⟫) ∧
    OnCell K i j (Z.m * ⟪u i,u j⟫)

def Scale {k : ℕ} (X : ℕ → Sample k) (c : ℝ) : Prop :=
  Tendsto (fun n => (X n).d) atTop atTop ∧
  Tendsto (fun n => (X n).d * (X n).s) atTop (nhds c)

/-- The three unmodified projected arrays in their given order. -/
def Aligned {k : ℕ} (X : ℕ → Sample k) (D A K : ℕ → Square) : Prop :=
  ∀ n, Grid (X n) (Equiv.refl _) (D n) (A n) (K n)

def Convergence (D A K : ℕ → Square) (d a k : Square) : Prop :=
  OperatorLimit D d ∧ OperatorLimit A a ∧ OperatorLimit K k

def Strong (D A K : ℕ → Square) (d a k : Square) : Prop :=
  Tendsto D atTop (nhds d) ∧ Tendsto A atTop (nhds a) ∧ Tendsto K atTop (nhds k)

/-- The weak and strong limits, including the loss of trace. -/
def Conclusion (h : ℕ) (c : ℝ) (D A K : ℕ → Square) (d a k : Square) : Prop :=
  Admissible h c d a k ∧ WeakLimit D d ∧ WeakLimit A a ∧ WeakLimit K k ∧
  Tendsto K atTop (nhds k) ∧
  Tendsto (fun n => trace (K n) - ‖A n - a‖^2) atTop (nhds (trace k)) ∧
  BddAbove (traceSet k) ∧ 0 ≤ trace k ∧ trace k ≤ c

/-- Preparation retains the actual labels and ceilings on the tail. -/
def Preparation (k : ℕ) (c : ℝ) : Prop :=
  ∀ (d : ℕ → ℕ) (s : ℕ → ℝ) (x : ∀ i, Fin (2*d i+k) → Space (d i)),
    Tendsto d atTop atTop → Tendsto (fun i => d i * s i) atTop (nhds c) →
    (∀ᶠ i in atTop, Code (x i) (s i)) →
    ∃ X : ℕ → Sample k, Scale X c ∧
      ∀ᶠ i in atTop, ∃ (hc : Code (x i) (s i)) (m b : ℕ)
        (p : SC.Pairing (x i) (Real.sqrt (d i))⁻¹ m b) (Y : SC.Projected p (s i)),
        X i = ⟨d i,s i,x i,hc,m,b,p,Y⟩

/-- One permutation per order acts on all three blocks. -/
def Compactness (h k : ℕ) (c : ℝ) : Prop :=
  ∀ X : ℕ → Sample k, Scale X c →
    ∃ (φ : ℕ → ℕ) (p : ∀ n, Equiv.Perm (Fin (X (φ n)).m))
      (D A K : ℕ → Square) (d a b : Square),
      StrictMono φ ∧ (∀ n, Grid (X (φ n)) (p n) (D n) (A n) (K n)) ∧
      Convergence D A K d a b ∧ Conclusion h c D A K d a b

def AllLimits (h k : ℕ) (c : ℝ) : Prop :=
  ∀ (X : ℕ → Sample k) (D A K : ℕ → Square) (d a b : Square),
    Scale X c → Aligned X D A K → Convergence D A K d a b → Conclusion h c D A K d a b

/-- The dimension is exactly n for every sufficiently large n. -/
def Recovery (h k : ℕ) (c : ℝ) : Prop :=
  ∀ d a b : Square, Admissible h c d a b →
    ∃ (X : ℕ → Sample k) (D A K : ℕ → Square),
      (∀ᶠ n in atTop, (X n).d = n) ∧ Scale X c ∧ Aligned X D A K ∧ Strong D A K d a b

end Interval

open PaperStatements.Interval

def Theorem_6_1 : Prop := Theorem_6_1_minimum ∧
  ∀ h : ℕ, 1 ≤ h → ∀ k : ℕ, (k = 2*h-1 ∨ k = 2*h) → ∀ c : ℝ,
    Preparation k c ∧ Compactness h k c ∧ AllLimits h k c ∧ Recovery h k c

/-! ## Section 7. The first minimum and the gap -/

open MeasureTheory

namespace Interval

/-- V has kernel v and kills the constants. The positive square root
of I + V² is I + H, with kernel h for the correction H. -/
def Reciprocal (v h : Square) : Prop :=
  Bounded v ∧ (∀ᵐ z ∂measure.prod measure, v z = v z.swap) ∧
    (∀ᵐ z ∂measure.prod measure, h z + |v z| ≤ 2) ∧
    ∃ V H : Operator, Acts V v ∧ Acts H h ∧ V (Lp.const 2 measure (1:ℝ)) = 0 ∧
      (1+H).IsPositive ∧ (1+H)*(1+H) = 1 + V*V

end Interval

/-- Reciprocal form of the first minimum, with the change of orientation
written on the actual kernel values. -/
def Theorem_7_1 : Prop :=
  IsLeast {c : ℝ | FeasibleCost 1 c} 1 ∧
    ∀ d a k : Square, Admissible 1 1 d a k ↔
      ∃ (ε : ℝ → ℝ) (v h : Square), Measurable ε ∧ (∀ x, |ε x| = 1) ∧
        Reciprocal v h ∧ k = (1/2:ℝ) • h ∧
        ∀ᵐ z ∂measure.prod measure,
          ε z.1 * d z * ε z.2 = 1 - k z ∧ a z * ε z.2 = -v z / 2

/-- The three conditions concern whole rectangles in the equal partition. -/
def Corollary_7_2 : Prop :=
  ∀ v h : Square, Reciprocal v h → ∀ m : ℕ, 2 ≤ m →
    let k := (1/2:ℝ) • h
    ((∃ C D : Matrix (Fin m) (Fin m) ℝ, StochasticPair C D ∧
      ∀ i j, OnCell v i j (m * (C i j - D i j))) ↔ ∀ i : Fin m, OnCell k i i 1) ∧
    ((∀ i : Fin m, OnCell k i i 1) ↔
      (∀ i j : Fin m, ∃ c : ℝ, OnCell v i j c) ∧ trace k = 1)

namespace Interval
open SC.Limit (Sample)

/-- Use the largest product of distinct labels, even for a loose ceiling. -/
def maximum (Z : Sample 2) : ℝ :=
  sSup {s : ℝ | ∃ i j, i ≠ j ∧ ⟪Z.x i,Z.x j⟫ = s}

/-- With m = d+1 this is m(m−1) times the excess over 1/(m+1). -/
def gap (Z : Sample 2) : ℝ :=
  ((Z.d:ℝ)+1)*Z.d*(maximum Z - 1/((Z.d:ℝ)+2))

def SmallMaximum (X : ℕ → Sample 2) : Prop :=
  (fun n => maximum (X n) - 1/((X n).d+2:ℝ)) =o[atTop]
    (fun n => 1/((X n).d+1:ℝ)^2)

def ConvergenceCriterion : Prop :=
  ∀ k : ℕ, (k = 1 ∨ k = 2) → ∀ (X : ℕ → Sample k) (D A K : ℕ → Square) (d a b : Square),
    Scale X 1 → Aligned X D A K → Convergence D A K d a b →
    Tendsto D atTop (nhds d) ∧ Tendsto K atTop (nhds b) ∧
      (Strong D A K d a b ↔ Tendsto (fun n => trace (K n)) atTop (nhds (trace b)))

/-- The mixed inequality is eventual for every positive error. The liminf
in the second-order inequality may be infinite. -/
def GapBound : Prop :=
  ∀ (X : ℕ → Sample 2) (D A K : ℕ → Square) (d a b : Square),
    Scale X 1 → Aligned X D A K → Convergence D A K d a b →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      1 - trace b - ε ≤ 1/2 * gap (X n) + ‖A n - a‖^2) ∧
    (Strong D A K d a b →
      ((2*(1-trace b):ℝ) : EReal) ≤ liminf (fun n => (gap (X n) : EReal)) atTop) ∧
    ((∀ᶠ n in atTop, maximum (X n) = ρ (X n).d (2*(X n).d+2)) → SmallMaximum X) ∧
    (SmallMaximum X →
      Tendsto (fun n => |A n|) atTop (nhds (Lp.const 2 (measure.prod measure) (1:ℝ) - b)) ∧
      (Strong D A K d a b ↔ trace b = 1))

/-- Equality in the second-order inequality at every center trace. -/
def SharpGap : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    ∃ (X : ℕ → Sample 2) (D A K : ℕ → Square) (d a b : Square),
      Scale X 1 ∧ Aligned X D A K ∧ Convergence D A K d a b ∧
      Admissible 1 1 d a b ∧ trace b = t ∧ Strong D A K d a b ∧
      Tendsto (fun n => gap (X n)) atTop (nhds (2*(1-t)))

end Interval

def Theorem_7_3 : Prop := ConvergenceCriterion ∧ GapBound ∧ SharpGap

end PaperStatements

/-! ## Sections 8–11. Growing excess -/

namespace PaperStatements
open EndStatement Filter Asymptotics
open scoped RealInnerProductSpace

/-- The normalized fourth-moment budget below the transition. -/
def Ψ (n k : ℕ) (s : ℝ) : ℝ :=
  let L := 1 + n * (s / (1-s))
  (L^4 + (L^3 - 2*k)^((4:ℝ)/3)) / n

def totalDefect {n d : ℕ} (x : Fin n → Space d) : ℝ :=
  ∑ i, Finset.univ.inf' ⟨i,Finset.mem_univ _⟩ (fun j => 1 + ⟪x i,x j⟫)

def Theorem_8_1 : Prop :=
  ∀ (d k : ℕ → ℕ) (s : ℕ → ℝ) (x : ∀ i, Fin (2*d i+k i) → Space (d i)),
    Tendsto d atTop atTop →
    (∀ᶠ i in atTop, 0 < k i ∧ 0 < s i ∧ s i < 1 ∧ Code (x i) (s i)) →
    let density := (fun i => ((2*d i+k i:ℕ):ℝ)) ~[atTop] (fun i => 2*(d i:ℝ))
    let paired := (fun i => totalDefect (x i)) =o[atTop]
      (fun i => (d i:ℝ)^((3:ℝ)/4))
    (limsup (fun i => (Ψ (2*d i+k i) (k i) (s i) : EReal)) atTop < 1 → density ∧ paired) ∧
    (density → ∀ α : ℝ, α < 1/2 →
      (∀ᶠ i in atTop, s i * (d i:ℝ)^((3:ℝ)/4) ≤ α) → paired)

/-- The full nullity of the projected differences. -/
def nullity {d n m b : ℕ} {s δ : ℝ} {x : Fin n → Space d}
    {P : SC.Pairing x δ m b} (Y : SC.Projected P s) :=
  Module.finrank ℝ (LinearMap.ker (Fintype.linearCombination ℝ
    (fun i => Y.Rᗮ.starProjection (P.W i))))

def Proposition_10_1 : Prop :=
  ∀ {d k m b : ℕ → ℕ} {s δ : ℕ → ℝ} {x : ∀ i, Fin (2*d i+k i) → Space (d i)}
    (P : ∀ i, SC.Pairing (x i) (δ i) (m i) (b i)),
    Tendsto d atTop atTop →
    (∀ᶠ i in atTop, Code (x i) (s i) ∧ 1 ≤ k i ∧ 0 < s i ∧ 0 < δ i) →
    Tendsto δ atTop (nhds 0) → s =o[atTop] δ →
    (fun i => (m i:ℝ)) ~[atTop] (fun i => (d i:ℝ)) →
    Tendsto (fun i => b i * s i) atTop (nhds 0) →
    Tendsto (fun i => s i * ∑ j, ‖(P i).U j‖^2) atTop (nhds 0) →
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in atTop, Nonempty (SC.Projected (P i) (s i)) ∧ ∀ Y : SC.Projected (P i) (s i),
        (k i+1)/2 ≤ nullity Y ∧ (1-ε)*Real.sqrt (nullity Y:ℝ) ≤ d i*s i

def Corollary_10_3 : Prop :=
  (∀ (k : ℕ → ℕ) (s : ℕ → ℝ), (∀ᶠ d in atTop, 0 < k d) →
    (∀ᶠ d in atTop, 0 < s d ∧ s d < 1 ∧ Feasible d (2*d+k d) (s d)) →
    1 ≤ liminf (fun d : ℕ => (max (d*s d / Real.sqrt (↑((k d+1)/2 : ℕ) : ℝ))
      (Ψ (2*d+k d) (k d) (s d)) : EReal)) atTop) ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, ∀ k : ℕ, 0 < k →
    (1-ε) * min (Real.sqrt (↑((k+1)/2 : ℕ) : ℝ) / d) (1 / (2*(d:ℝ)^((3:ℝ)/4))) ≤
      ρ d (2*d+k)) ∧
  (∀ k : ℕ → ℕ, Tendsto (fun d => (k d:ℝ)/Real.sqrt d) atTop atTop →
    ((1/2:ℝ) : EReal) ≤ liminf (fun d : ℕ =>
      (((d:ℝ)^((3:ℝ)/4) * ρ d (2*d+k d) : ℝ) : EReal)) atTop)

/-- The directions used in the antipodal construction satisfy an absolute
inner product bound before either sign is added. -/
def AntipodalAbsolute : Prop :=
  ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
    (fun d => (k d:ℝ)) =o[atTop] (fun d : ℕ => (d:ℝ)) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop,
      ∃ u : Fin (d+(k d+1)/2) → Space d, (∀ i, ⟪u i,u i⟫ = 1) ∧
        ∀ i j, i ≠ j → |⟪u i,u j⟫| ≤ (1+ε) * (Real.sqrt ((k d:ℝ)/2) / d)

def Proposition_11_1 : Prop :=
  ∀ q l : ℕ, 3 ≤ q → IsPrimePow q → 2 ≤ l → l ≤ q →
    let α := 1 / (((q:ℝ)-1) * Real.sqrt l)
    let β := ((q:ℝ)-l) / ((l:ℝ) * ((q:ℝ)-1))
    ρ (l*(q-1)) (l*q+q^2) ≤ max α β ∧
      (β ≤ α → ρ (l*(q-1)+1) (l*q+q^2) ≤ α^2 / (2*α-β))

/-- At the transition ceiling the total defect can be asymptotic to 2d. -/
def UnpairedExample : Prop :=
  ∀ k : ℕ → ℕ, (fun d => (k d:ℝ)) =o[atTop] (fun d : ℕ => (d:ℝ)^((3:ℝ)/4)) →
    ∃ (s : ℕ → ℝ) (x : ∀ d, Fin (2*d+k d) → Space d),
      (∀ᶠ d in atTop, Code (x d) (s d)) ∧
      Tendsto (fun d : ℕ => (d:ℝ)^((3:ℝ)/4)*s d) atTop (nhds (1/2)) ∧
      Tendsto (fun d => totalDefect (x d) / (d:ℝ)) atTop (nhds 2)

end PaperStatements

/-! ## Section 12. Capacity and antipodal codes -/

namespace SC.Capacity
open EndStatement

/-- The largest number of unit vectors with signed products at most `s`. -/
def capacity (d : ℕ) (s : ℝ) : ℕ := sSup {n : ℕ | Feasible d n s}

/-- Excess over the orthoplex. -/
def excess (d : ℕ) (s : ℝ) : ℕ := capacity d s - 2*d

/-- Bounded excess off the jump values of the paired constants. -/
def jump (κ : ℕ → ℝ) (c : ℝ) : ℕ := 2 * Set.ncard {h : ℕ | 1 ≤ h ∧ κ h < c}

/-- The lower boundary for the scaled product when the excess is of order
`d^(3/4)`. We minimize over `a = u/2` in the notation of Section 12. -/
def boundary (c : ℝ) : ℝ := sInf {a : ℝ | 0 ≤ a ∧ 2*c ≤ (2*a)^3 ∧
  2 ≤ (2*a)^4 + ((2*a)^3 - 2*c)^((4:ℝ)/3)}

end SC.Capacity

namespace PaperStatements
open SC.Capacity
open EndStatement Filter Asymptotics Real
open scoped Classical Topology

/-- Corollary 12.1. The even-excess limits determine all off-threshold jumps. -/
def Corollary_12_1 : Prop :=
  (∀ d : ℕ, 0 < d → ∀ s : ℝ, 0 ≤ s → s < 1 → ∀ k : ℕ,
    k ≤ excess d s ↔ ρ d (2*d+k) ≤ s) ∧
  (∀ κ : ℕ → ℝ,
    (∀ h : ℕ, 1 ≤ h → Tendsto (fun d : ℕ => (d:ℝ)*ρ d (2*d+2*h)) atTop (𝓝 (κ h))) →
    ∀ (s : ℕ → ℝ) (c : ℝ), (∀ᶠ d in atTop, 0 ≤ s d) →
    Tendsto (fun d : ℕ => (d:ℝ)*s d) atTop (𝓝 c) →
    (∀ h : ℕ, 1 ≤ h → c ≠ κ h) → ∀ᶠ d in atTop, excess d (s d) = jump κ c) ∧
  (∀ᶠ d : ℕ in atTop, excess d (1/((d:ℝ)+2)) =
    (if ∃ C D : Matrix (Fin (d+1)) (Fin (d+1)) ℝ, StochasticPair C D then 2 else 1))

/-- Corollary 12.2. The eventual bound by some `β < 1/2` expresses the strict
limsup condition even for sequences whose boundedness is initially unknown. -/
def Corollary_12_2 : Prop :=
  (∀ s : ℕ → ℝ, Tendsto (fun d : ℕ => (d:ℝ)*s d) atTop atTop →
    (∃ β : ℝ, β < 1/2 ∧ ∀ᶠ d : ℕ in atTop, (d:ℝ)^((3:ℝ)/4) * s d ≤ β) →
    (fun d : ℕ => (excess d (s d):ℝ)) ~[atTop] fun d : ℕ => 2*((d:ℝ)*s d)^2) ∧
  (∀ (k : ℕ → ℕ) (c : ℝ), 0 < c →
    Tendsto (fun d => (k d : ℝ) / (d:ℝ)^((3:ℝ)/4)) atTop (𝓝 c) →
    let u := fun d : ℕ => (d:ℝ)^((3:ℝ)/4) * ρ d (2*d+k d)
    boundary c ≤ liminf u atTop ∧ liminf u atTop ≤ limsup u atTop ∧
      limsup u atTop ≤ (if c ≤ 1 then 1/(2-c) else c)) ∧
  (∀ α : ℝ, 0 < α → α < 1/2 →
    (fun d : ℕ => (excess d (α / (d:ℝ)^((3:ℝ)/4)):ℝ)) ~[atTop]
      fun d : ℕ => 2 * α^2 * √(d:ℝ)) ∧
  ((∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, (1/2-ε) * √(d:ℝ) ≤
      (excess d ((1/2) / (d:ℝ)^((3:ℝ)/4)):ℝ)) ∧
    (fun d : ℕ => (excess d ((1/2) / (d:ℝ)^((3:ℝ)/4)):ℝ)) =o[atTop]
      (fun d : ℕ => (d:ℝ)^((3:ℝ)/4))) ∧
  (∀ α : ℝ, 1/2 < α → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      c * (d:ℝ)^((3:ℝ)/4) ≤ (excess d (α / (d:ℝ)^((3:ℝ)/4)):ℝ) ∧
      (excess d (α / (d:ℝ)^((3:ℝ)/4)):ℝ) ≤ C * (d:ℝ)^((3:ℝ)/4)) ∧
  boundary 0 = 1/2 ∧ (∀ c : ℝ, 0 < c → 1/2 < boundary c) ∧
  (∀ c : ℝ, 0 ≤ c → (c/4)^((1:ℝ)/3) ≤ boundary c) ∧
  (∀ c : ℝ, 0 ≤ c → c < 1/2 → |boundary c - 1/2 - c/6| ≤ 7*c^2)

end PaperStatements

namespace PaperStatements
open EndStatement Filter
open scoped RealInnerProductSpace

/-- The second paired constant lies in a half-open interval. -/
def KappaTwo : Prop :=
  ∃ c : ℝ, IsLeast {t : ℝ | Interval.FeasibleCost 2 t} c ∧
    Real.sqrt 2 < c ∧ c ≤ 3/2

/-- The optimum for the absolute inner products of n unit directions. -/
def absoluteOptimum (d n : ℕ) : ℝ :=
  sInf {t : ℝ | ∃ x : Fin n → Space d, (∀ i, ⟪x i,x i⟫ = 1) ∧
    ∀ i j, i ≠ j → |⟪x i,x j⟫| ≤ t}

/-- The antipodal minimum equals the unrestricted one exactly when the
unrestricted minimum admits a triple with both center kernels zero. -/
def AntipodalMinimum : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∃ c a : ℝ,
    IsLeast {t : ℝ | Interval.FeasibleCost h t} c ∧
    IsLeast {t : ℝ | ∃ d, Interval.Admissible h t d 0 0} a ∧
    Tendsto (fun d : ℕ => (d:ℝ) * absoluteOptimum d (d+h)) atTop (nhds a) ∧
    c ≤ a ∧ (c = a ↔ ∃ d, Interval.Admissible h c d 0 0)

end PaperStatements

/-! ## Appendix A. A balanced path of signs -/

namespace PaperStatements
open Filter Asymptotics

namespace Finite

variable {m : ℕ} [NeZero m]

def cubicMean (e : ZMod m → ℝ) : ℝ :=
  Matrix.trace (Matrix.circulant e ^ 3) / m

def endpointError (m : ℕ) : ℝ := 10^11 * (m:ℝ) * Real.log m

/-- The columns at times 0 through l describe symmetric circulants.
Four changed offsets with the same signed count swap two opposite pairs. -/
def SignPath (l : ℕ) (e : ℕ → ZMod m → ℝ) : Prop :=
  (∀ n ≤ l, (∀ x, e n (-x) = e n x) ∧ e n 0 = 0 ∧ ∀ x, x ≠ 0 → |e n x| = 1) ∧
  (∃ r : ℝ, |r| ≤ 2 ∧ ∀ n ≤ l, ∑ x, e n x = r) ∧
  (∀ n < l, (Finset.univ.filter fun x => e n x ≠ e (n+1) x).card = 4) ∧
  (∀ n ≤ l, ∀ x : EuclideanSpace ℝ (ZMod m),
    ‖(Matrix.circulant (e n)).toEuclideanLin x‖ ≤ 20200 * (m:ℝ)^((7:ℝ)/10) * ‖x‖) ∧
  (∀ n ≤ l, ∀ i, i ≠ 0 → |(Matrix.circulant (e n) ^ 2) 0 i| ≤
    10^5 * Real.sqrt (Real.log m) * Real.sqrt m) ∧
  |cubicMean (e 0) + (m:ℝ)^((11:ℝ)/10)/4| ≤ endpointError m ∧
  |cubicMean (e l) - (m:ℝ)^((11:ℝ)/10)/4| ≤ endpointError m

end Finite

def Lemma_A_1 : Prop :=
  Finite.endpointError =o[atTop] (fun m : ℕ => (m:ℝ)^((11:ℝ)/10)) ∧
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], ∃ (l : ℕ) (e : ℕ → ZMod m → ℝ), Finite.SignPath l e

def Lemma_A_2 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ [NeZero m] (l : ℕ) (e : ℕ → ZMod m → ℝ), Finite.SignPath l e →
    ∃ n ≤ l, ∃ (v : ZMod m → ℝ) (r : ℝ),
      let V := Matrix.circulant v
      V.IsSymm ∧ V = Finite.step (Matrix.circulant (e n)) V ∧
      (∀ i, ∑ j, V i j = r) ∧ |r| ≤ 10^11 * Real.sqrt (Real.log m) / (m:ℝ)^((3:ℝ)/2)

end PaperStatements
