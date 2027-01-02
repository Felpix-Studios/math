import Mathlib

/-!
# Independent specification of the principal spherical code claims

This file imports Mathlib alone. It spells out the signed optimization
problem, the two-extra-point classification, the projection bounds, the interval
kernel limits and minimizers, the growing-excess estimates, the finite
affine construction, the capacity estimates and the sign paths. Each comparison has
a second, deliberately different specification. The inspector checks
the constructor and arity of each nominal structure and verifies the
primitive fields used to reconstruct the projected blocks.
-/

noncomputable section
namespace Reference
open Filter Asymptotics
open scoped RealInnerProductSpace Classical Topology

abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Family (d n : ℕ) := Fin n → V d
abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def valid {ι : Type} {d : ℕ} (x : ι → V d) (u : ℝ) : Prop :=
  (∀ i, ⟪x i,x i⟫ = 1) ∧ (∀ i j, i ≠ j → ⟪x i,x j⟫ ≤ u)

def rho (d n : ℕ) := sInf {u : ℝ | ∃ x : Family d n, valid x u}

def unsigned (d n : ℕ) :=
  sInf {u : ℝ | ∃ x : Family d n, (∀ i, ⟪x i,x i⟫ = 1) ∧
    ∀ i j, i ≠ j → |⟪x i,x j⟫| ≤ u}

def cap (d : ℕ) : ℝ := 1 / ((d:ℝ) + 2)
def delta (d : ℕ) := rho d (2*d+2) - cap d
def scaled (d k : ℕ) := (d:ℝ) * rho d (2*d+k)
def size (d : ℕ) := (d:ℝ)^((3:ℝ)/4)

/-! ## Sections 1 and 4 -/

def optimizers (n d : ℕ) : Prop :=
  ∃ x : Fin n → Family d (2*d+2), (∀ i, valid (x i) (cap d)) ∧
    ∀ i j, i ≠ j → ¬ ∃ π : Equiv.Perm (Fin (2*d+2)),
      ∀ a b, ⟪x i a,x i b⟫ = ⟪x j (π a),x j (π b)⟫

def frequency (good : ℕ → Prop) : Prop :=
  ∀ a b : ℕ, 0 < b →
    Tendsto (fun m : ℕ =>
      ((Finset.filter (fun i => good (a+b*i)) (Finset.range m)).card : ℝ) / m) atTop (𝓝 1)

def density (n : ℕ) := frequency (fun d => 10^6 ≤ d ∧ optimizers n d)

def twoExtra (cutoff : ℕ) : Prop :=
  (∀ d, cutoff ≤ d → cap d ≤ rho d (2*d+2)) ∧
  (∀ d q : ℕ, 10^6 ≤ d → IsPrimePow q → q % 4 = 1 → q ∣ d+1 → rho d (2*d+2) = cap d) ∧
  (∀ n, 0 < n → density n) ∧
  delta =O[atTop] (fun d : ℕ => Real.sqrt (Real.log d) / (d:ℝ)^((7:ℝ)/2))

def exact := twoExtra (10^6)
def earlier := twoExtra (10^5)
def powerBound (p : ℝ) := delta =O[atTop] (fun d : ℕ => 1 / (d:ℝ)^p)
def purePower := powerBound (7/2)
def slower := powerBound (5/2)

def evenLimits (a : ℕ → ℝ) : Prop :=
  ∀ h : ℕ, 1 ≤ h →
    Tendsto (fun d : ℕ => (d:ℝ) * rho d (2*d+2*h)) atTop (𝓝 (a h))

def pairs (start : ℕ) : Prop :=
  ∃ a : ℕ → ℝ, a 1 = 1 ∧ (∀ h, start ≤ h → Real.sqrt h < a h) ∧
    (a ~[atTop] (fun h : ℕ => Real.sqrt h)) ∧
    ∀ h : ℕ, 1 ≤ h →
      Tendsto (fun d : ℕ => (d:ℝ) * rho d (2*d+2*h-1)) atTop (𝓝 (a h)) ∧
      Tendsto (fun d : ℕ => (d:ℝ) * rho d (2*d+2*h)) atTop (𝓝 (a h))

def paired := pairs 2
def strictAtOne := pairs 1

def small (k : ℕ → ℕ) := (fun d => (k d:ℝ)) =o[atTop] size

def transitionAt (r : ℝ) : Prop :=
  (∀ k : ℕ → ℕ, Tendsto k atTop atTop → small k →
    (fun d => rho d (2*d+k d)) ~[atTop]
      (fun d => min (Real.sqrt ((k d:ℝ)/2) / d) (1 / (r*size d)))) ∧
  (∀ a b : ℝ, 0 < a → 0 < b → ∃ l u : ℝ, 0 < l ∧ 0 < u ∧
    ∀ᶠ d : ℕ in atTop, ∀ k : ℕ, a * Real.sqrt d ≤ k → (k:ℝ) ≤ b * size d →
      l ≤ size d * rho d (2*d+k) ∧ size d * rho d (2*d+k) ≤ u)

def transition := transitionAt 2
def shifted := transitionAt 3

def profileAt (offset : ℕ) : Prop :=
  ∀ a : ℕ → ℝ, evenLimits a → ∀ k : ℕ → ℕ, (∀ d, 0 < k d) → small k →
    (fun d => scaled d (k d)) ~[atTop]
      (fun d => min (a ((k d+offset)/2)) ((d:ℝ)^((1:ℝ)/4) / 2))

def profile := profileAt 1
def floorProfile := profileAt 0

/-! ## Section 3 -/

abbrev PairPredicate := ∀ {ι : Type} [Fintype ι] [DecidableEq ι],
  Matrix ι ι ℝ → Matrix ι ι ℝ → Prop

/-- The scalar in the positive form distinguishes the real constructor
from its negative control. Both matrix product equations are required. -/
def requiredFields (P : PairPredicate) (r : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {C D : Matrix ι ι ℝ},
    C.IsSymm → D.IsSymm →
    (∀ i j, 0 ≤ C i j) → (∀ i j, 0 ≤ D i j) →
    (∀ i, C i i = 0) → (∀ i, D i i = 0) →
    (∀ i, ∑ j, C i j = 1) → (∀ i, ∑ j, D i j = 1) →
    C * D + C * D = C + D → D * C + D * C = C + D →
    (∀ v : ι → ℝ, ∑ i, v i = 0 → v ≠ 0 →
      0 < dotProduct v ((1 - r • C).mulVec v)) → P C D

def stochastic (P : PairPredicate) := requiredFields P 2
def wrongForm (P : PairPredicate) := requiredFields P 1

abbrev Labels (d : ℕ) := (Fin (d+1) ⊕ Fin (d+1)) ≃ Fin (2*d+2)

def gram {d : ℕ} (r : ℝ) (x y : Family d (d+1)) (C D : Square (d+1)) : Prop :=
  let m := (Fintype.card (Fin (d+1)):ℝ)
  let w := m / (m+1)
  let I := fun i j : Fin (d+1) => if i = j then (1:ℝ) else 0
  (∀ i j, ⟪x i,x j⟫ = w * (I i j + 1/m - r * C i j)) ∧
  (∀ i j, ⟪y i,y j⟫ = w * (I i j + 1/m - r * D i j)) ∧
  (∀ i j, ⟪x i,y j⟫ = w * (1/m - I i j))

def classify (P : PairPredicate) (r : ℝ) : Prop :=
  (∀ d : ℕ, 10^6 ≤ d → ∀ x : Family d (2*d+2), valid x (cap d) →
    ∃ (p : Labels d) (C D : Square (d+1)), P C D ∧
      gram r (fun i => x (p (.inl i))) (fun i => x (p (.inr i))) C D) ∧
  (∀ d : ℕ, ∀ C D : Square (d+1), P C D →
    ∃ x y : Family d (d+1), gram r x y C D ∧ valid (Sum.elim x y) (cap d) ∧
      ∃ i j, i ≠ j ∧ ⟪x i,y j⟫ = cap d) ∧
  (∀ m : ℕ, ∀ C D E F : Square m, P C D → P E F →
    (∀ i j, C i j = 0 ↔ E i j = 0) → C = E ∧ D = F) ∧
  (∀ d : ℕ, 10^6 ≤ d →
    Set.Finite {g : Fin (2*d+2) → Fin (2*d+2) → ℝ |
      ∃ x : Family d (2*d+2), valid x (cap d) ∧ ∀ i j, g i j = ⟪x i,x j⟫})

def classification (P : PairPredicate) := classify P 2
def wrongGram (P : PairPredicate) := classify P 3

def cross {d : ℕ} (x : Family d (2*d+2)) (p : Labels d) (i j : Fin (d+1)) :=
  ⟪x (p (.inl i)), x (p (.inr j))⟫

def matched (budget : ℝ) : Prop :=
  ∀ d : ℕ, 10^6 ≤ d → ∀ x : Family d (2*d+2), valid x (cap d) →
    ∃ p : Labels d, (∀ i, 1 + cross x p i i < 512 * cap d) ∧
      (∑ i, (1 + cross x p i i)) ≤ budget

def matching := matched 38
def loose := matched 39

def stable (r : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 10^15 ≤ d → ∀ t : ℝ, 0 ≤ t → t ≤ 1/10^15/((d:ℝ)+1) →
    ∀ x : Family d (2*d+2), valid x (cap d + t) →
    ∃ p : Labels d,
      let e := fun i => (1 + cross x p i i)/2 - cap d
      let m := (d:ℝ) + 1
      (∀ i, e i ≤ C*t) ∧
      (∑ i, |e i|) ≤ (r + C/m) * (m*d*t) ∧
      (∑ i, ∑ j, |cross x p i j - cap d + (if i=j then m*cap d else 0)|) ≤ C*m^2*t

def stability := stable (1/2)
def wrongCoefficient := stable (1/3)

/-! ## Section 6 -/

namespace Kernels
open MeasureTheory Module

abbrev dx : Measure ℝ := volume.restrict (Set.Ioc 0 1)
abbrev H := Lp ℝ 2 dx
abbrev B := Lp ℝ 2 (dx.prod dx)
abbrev Op := H →L[ℝ] H

def bounded (b : B) : Prop := ∃ L : ℝ, 0 ≤ L ∧ ∀ᵐ p ∂dx.prod dx, |b p| ≤ L
def symmetric (b : B) : Prop := ∀ᵐ p ∂dx.prod dx, b p = b p.swap
def integralOf (b : B) (U : Op) : Prop :=
  ∀ v : H, ∀ᵐ x ∂dx, U v x = ∫ y, v y * b (x,y) ∂dx

def schur (h : ℕ) (T A F Q : Op) : Prop :=
  T.IsPositive ∧ (star Q = Q ∧ T*Q = Q*T ∧ T*Q*T = T ∧ Q*T*Q = Q) ∧
  (∀ v : H, T v = 0 → A v = 0) ∧ F.IsPositive ∧
  FiniteDimensional ℝ (LinearMap.ker T.toLinearMap) ∧
  FiniteDimensional ℝ (LinearMap.range F.toLinearMap) ∧
  finrank ℝ (LinearMap.range F.toLinearMap) + h ≤ finrank ℝ (LinearMap.ker T.toLinearMap)

def admissible (h : ℕ) (c : ℝ) (d a k : B) : Prop :=
  bounded d ∧ bounded a ∧ bounded k ∧ symmetric d ∧ symmetric k ∧
  (∀ᵐ p ∂dx.prod dx, ∀ s t : ℝ, |s| = 1 → |t| = 1 →
    k p + s * a p.swap + t * a p - (s*t) * d p ≤ c) ∧
  ∃ D A K Q : Op, integralOf d D ∧ integralOf a A ∧ integralOf k K ∧
    schur h (1-D) A (K - A*Q*star A) Q

def costs (h : ℕ) : Set ℝ := {c | ∃ d a k : B, admissible h c d a k}

def wrongRank (h : ℕ) := admissible (h+1)

def acts (U : Op) (b : B) := integralOf b U
def transpose (U : Op) (b : B) : Prop :=
  ∀ v : H, ∀ᵐ x ∂dx, U v x = ∫ y, v y * b (y,x) ∂dx

def convergesTo (target : Op → Op) (b : ℕ → B) (q : B) : Prop :=
  ∃ (T : ℕ → Op) (U : Op), (∀ i, integralOf (b i) (T i)) ∧ integralOf q U ∧
    Tendsto T atTop (𝓝 (target U))

def operatorLimit := convergesTo id
def adjointLimit := convergesTo star

def weak (b : ℕ → B) (q : B) : Prop :=
  ∀ w : B, Tendsto (fun i => ⟪b i,w⟫) atTop (𝓝 ⟪q,w⟫)

def oneTest (b : ℕ → B) (q : B) : Prop :=
  Tendsto (fun i => ⟪b i,q⟫) atTop (𝓝 ⟪q,q⟫)

def sums (k : B) : Set ℝ :=
  {s | ∃ T : Op, integralOf k T ∧ ∃ (r : ℕ) (v : Fin r → H),
    Orthonormal ℝ v ∧ s = ∑ i, ⟪v i,T (v i)⟫}

def trace (k : B) := sSup (sums k)
def infimum (k : B) := sInf (sums k)

def cell {m : ℕ} (i : Fin m) := Set.Ioc ((i:ℝ)/m) (((i:ℝ)+1)/m)

def value {m : ℕ} (b : B) (i j : Fin m) (c : ℝ) : Prop :=
  ∀ᵐ p ∂dx.prod dx, p.1 ∈ cell i → p.2 ∈ cell j → b p = c

def swapped {m : ℕ} (b : B) (i j : Fin m) := value b j i

end Kernels

def minimumAt (required : ℕ → ℕ) : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∃ c : ℝ, IsLeast (Kernels.costs (required h)) c ∧
    Tendsto (fun d : ℕ => (d:ℝ) * rho d (2*d+2*h-1)) atTop (𝓝 c) ∧
    Tendsto (fun d : ℕ => (d:ℝ) * rho d (2*d+2*h)) atTop (𝓝 c)

def kernelMinimum := minimumAt id
/-- Require one more null direction for the same residual rank and excesses. -/
def extraNullity := minimumAt Nat.succ

namespace Kernels
open MeasureTheory Module

/-! ## First minimizers and their equal cells -/

def reciprocalAt (bound : ℝ) (v h : B) : Prop :=
  bounded v ∧ symmetric v ∧ (∀ᵐ p ∂dx.prod dx, h p + |v p| ≤ bound) ∧
  ∃ U R : Op, integralOf v U ∧ integralOf h R ∧ U (Lp.const 2 dx (1:ℝ)) = 0 ∧
    (1+R).IsPositive ∧ (1+R)*(1+R) = 1+U*U

def reciprocal := reciprocalAt 2
def slack := reciprocalAt 3

def firstAt (den : ℝ) : Prop :=
  IsLeast (costs 1) 1 ∧ ∀ d a k : B, admissible 1 1 d a k ↔
    ∃ (e : ℝ → ℝ) (v h : B), Measurable e ∧ (∀ x, |e x| = 1) ∧
      reciprocal v h ∧ k = (1/2:ℝ) • h ∧
      ∀ᵐ p ∂dx.prod dx, e p.1 * d p * e p.2 = 1 - k p ∧ a p * e p.2 = -v p / den

def first := firstAt 2
def doubleMixed := firstAt 1

def rectangles (P : PairPredicate) (target : ℝ) : Prop :=
  ∀ v h : B, reciprocal v h → ∀ m : ℕ, 2 ≤ m →
    let k := (1/2:ℝ) • h
    let diag := ∀ i : Fin m, value k i i 1
    ((∃ U W : Square m, P U W ∧ ∀ i j, value v i j (m*(U i j - W i j))) ↔ diag) ∧
    (diag ↔ (∀ i j : Fin m, ∃ r : ℝ, value v i j r) ∧ trace k = target)

def equalCells (P : PairPredicate) := rectangles P 1
def halfTrace (P : PairPredicate) := rectangles P (1/2)

/-! ## Finite samples

Only the nominal types, primitive fields and sample constructor come from
the statement object. The reference reconstructs the input conditions,
projected arrays and limit predicates from these fields.
-/

abbrev PairType := ∀ {d n : ℕ}, Family d n → ℝ → ℕ → ℕ → Type
abbrev ProjectionType (P : PairType) :=
  ∀ {d n m b : ℕ} {r : ℝ} {x : Family d n}, P x r m b → ℝ → Type

def sampleFields (P : PairType) (Q : ProjectionType P) (S : ℕ → Type)
    (cut : ℕ → ℝ) : Type :=
  ∀ {k : ℕ} (d : ℕ) (s : ℝ) (x : Family d (2*d+k)), valid x s →
    ∀ (m b : ℕ) (p : P x (cut d) m b), Q p s → S k

def radius (d : ℕ) := (Real.sqrt d)⁻¹

structure Data where
  P : PairType
  labels : ∀ {d n : ℕ} {x : Family d n} {r : ℝ} {m b : ℕ},
    P x r m b → ((Fin m ⊕ Fin m) ⊕ Fin b) ≃ Fin n
  Q : ProjectionType P
  space : ∀ {d n m b : ℕ} {r : ℝ} {x : Family d n} {p : P x r m b} {s : ℝ},
    Q p s → Submodule ℝ (V d)
  S : ℕ → Type
  d : ∀ {k}, S k → ℕ
  s : ∀ {k}, S k → ℝ
  x : ∀ {k} (z : S k), Family (d z) (2*d z+k)
  m : ∀ {k}, S k → ℕ
  b : ∀ {k}, S k → ℕ
  pairing : ∀ {k} (z : S k), P (x z) (radius (d z)) (m z) (b z)
  projection : ∀ {k} (z : S k), Q (pairing z) (s z)
  make : sampleFields P Q S radius

def defect {d n : ℕ} (x : Family d n) (i : Fin n) :=
  Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ (fun j => 1 + ⟪x i,x j⟫)

def pairFields (D : Data) (close : ℝ → ℝ → Prop) : Type :=
  ∀ {d n : ℕ} {x : Family d n} {r : ℝ} {m b : ℕ}
    (e : ((Fin m ⊕ Fin m) ⊕ Fin b) ≃ Fin n),
    let l := fun i => e (.inl (.inl i))
    let u := fun i => e (.inl (.inr i))
    let a := fun i => 1 + ⟪x (l i),x (u i)⟫
    (∀ i, close (a i) r) → (∀ j, r < defect x (e (.inr j))) →
    (∀ i, defect x (l i) = a i) → (∀ i, defect x (u i) = a i) → D.P x r m b

def centered (F : Data) {d n m b : ℕ} {x : Family d n} {r : ℝ}
    (p : F.P x r m b) (i : Fin m) :=
  (2:ℝ)⁻¹ • (x (F.labels p (.inl (.inl i))) + x (F.labels p (.inl (.inr i))))

def difference (F : Data) {d n m b : ℕ} {x : Family d n} {r : ℝ}
    (p : F.P x r m b) (i : Fin m) :=
  (2:ℝ)⁻¹ • (x (F.labels p (.inl (.inl i))) - x (F.labels p (.inl (.inr i))))

def projectionFields (D : Data) (loss : ℝ) : Type :=
  ∀ {d n m b : ℕ} {r : ℝ} {x : Family d n} {p : D.P x r m b} {s : ℝ}
    (R : Submodule ℝ (V d)),
    let l := fun i => x (D.labels p (.inl (.inl i)))
    let u := fun i => x (D.labels p (.inl (.inr i)))
    let z := fun i => x (D.labels p (.inr i))
    let center := centered D p
    let diff := difference D p
    let y := fun i (a : Bool) => if a then l i else u i
    let pr := fun w => w - R.starProjection w
    finrank ℝ R = (b+1)/2 → ∀ M : ℝ, 0 ≤ M → M ≤ 10*b →
      ∀ v : V d, v ∈ R → ‖v‖^2 = M+s*M^2 → ‖v‖^2 ≤ 10*b →
      ∀ t : Fin m → ℝ, (∀ i, 1 ≤ t i) →
      (∀ i, t i = (1+2*s*M) - 2*⟪v,center i⟫) →
      (∀ i j, i ≠ j → ∀ a a', ⟪pr (y i a),pr (y j a')⟫ ≤ s*t i*t j) →
      (∀ i, ‖R.starProjection (diff i)‖^2 ≤ loss * (‖center i‖^2 + b*s^2)) →
      (∃ e : Fin ((b+1)/2) ↪ Fin b, R = Submodule.span ℝ (Set.range (z ∘ e))) → D.Q p s

def pairing (D : Data) := pairFields D (· ≤ ·)
def strictPairing (D : Data) := pairFields D (· < ·)
def projected (D : Data) := projectionFields D 100
def largerLoss (D : Data) := projectionFields D 101
def sample (D : Data) := sampleFields D.P D.Q D.S radius
def smallerRadius (D : Data) := sampleFields D.P D.Q D.S (fun d => (d:ℝ)⁻¹)

/-! ## Projections and convergence on the interval -/

def gridWith (F : Data) (mix : ℝ → ℝ) {k : ℕ} (z : F.S k)
    (p : Equiv.Perm (Fin (F.m z))) (D A K : B) : Prop :=
  let m := F.m z
  let pr := (F.space (F.projection z))ᗮ.starProjection
  let u := fun i => pr (centered F (F.pairing z) (p i))
  let w := fun i => pr (difference F (F.pairing z) (p i))
  (m = 0 → D = 0 ∧ A = 0 ∧ K = 0) ∧
  ∀ i j : Fin m,
    value D i j (m * ((if i = j then 1 else 0) - ⟪w i,w j⟫)) ∧
    value A i j (m * mix ⟪u i,w j⟫) ∧ value K i j (m * ⟪u i,u j⟫)

def grid (F : Data) {k : ℕ} := gridWith F (k := k) id
def reversedMixed (F : Data) {k : ℕ} := gridWith F (k := k) Neg.neg

def scale (F : Data) {k : ℕ} (X : ℕ → F.S k) (c : ℝ) : Prop :=
  Tendsto (fun n => F.d (X n)) atTop atTop ∧
  Tendsto (fun n => F.d (X n) * F.s (X n)) atTop (𝓝 c)

def aligned (F : Data) {k : ℕ} (X : ℕ → F.S k) (D A K : ℕ → B) : Prop :=
  ∀ n, grid F (X n) (Equiv.refl _) (D n) (A n) (K n)

def convergence (D A K : ℕ → B) (d a b : B) : Prop :=
  operatorLimit D d ∧ operatorLimit A a ∧ operatorLimit K b

def strong (D A K : ℕ → B) (d a b : B) : Prop :=
  Tendsto D atTop (𝓝 d) ∧ Tendsto A atTop (𝓝 a) ∧ Tendsto K atTop (𝓝 b)

def limitBounds (h : ℕ) (c : ℝ) (D A K : ℕ → B) (d a b : B) : Prop :=
  admissible h c d a b ∧ weak D d ∧ weak A a ∧ weak K b ∧ Tendsto K atTop (𝓝 b) ∧
  Tendsto (fun n => trace (K n) - ‖A n - a‖^2) atTop (𝓝 (trace b)) ∧
  BddAbove (sums b) ∧ 0 ≤ trace b ∧ trace b ≤ c

def prepare (F : Data) (k : ℕ) (c : ℝ) : Prop :=
  ∀ (d : ℕ → ℕ) (s : ℕ → ℝ) (x : ∀ i, Family (d i) (2*d i+k)),
    Tendsto d atTop atTop → Tendsto (fun i => d i * s i) atTop (𝓝 c) →
    (∀ᶠ i in atTop, valid (x i) (s i)) →
    ∃ X : ℕ → F.S k, scale F X c ∧ ∀ᶠ i in atTop,
      ∃ (h : valid (x i) (s i)) (m b : ℕ) (p : F.P (x i) (radius (d i)) m b) (Y : F.Q p (s i)),
        X i = F.make (d i) (s i) (x i) h m b p Y

def subsequence (F : Data) (h k : ℕ) (c : ℝ) : Prop :=
  ∀ X : ℕ → F.S k, scale F X c →
    ∃ (φ : ℕ → ℕ) (p : ∀ n, Equiv.Perm (Fin (F.m (X (φ n)))))
      (D A K : ℕ → B) (d a b : B),
      StrictMono φ ∧ (∀ n, grid F (X (φ n)) (p n) (D n) (A n) (K n)) ∧
      convergence D A K d a b ∧ limitBounds h c D A K d a b

def allLimits (F : Data) (h k : ℕ) (c : ℝ) : Prop :=
  ∀ (X : ℕ → F.S k) (D A K : ℕ → B) (d a b : B),
    scale F X c → aligned F X D A K → convergence D A K d a b → limitBounds h c D A K d a b

def recovery (F : Data) (dim : ℕ → ℕ) (h k : ℕ) (c : ℝ) : Prop :=
  ∀ d a b : B, admissible h c d a b →
    ∃ (X : ℕ → F.S k) (D A K : ℕ → B),
      (∀ᶠ n in atTop, F.d (X n) = dim n) ∧ scale F X c ∧ aligned F X D A K ∧ strong D A K d a b

def limitsAt (F : Data) (dim : ℕ → ℕ) : Prop :=
  kernelMinimum ∧ ∀ h : ℕ, 1 ≤ h → ∀ k : ℕ, (k = 2*h-1 ∨ k = 2*h) → ∀ c : ℝ,
    prepare F k c ∧ subsequence F h k c ∧ allLimits F h k c ∧ recovery F dim h k c

def limits (F : Data) := limitsAt F id
def evenDimensions (F : Data) := limitsAt F (fun n => 2*n)

/-! ## The first gap and the convergence criterion -/

def peak (F : Data) (z : F.S 2) :=
  sSup {s : ℝ | ∃ i j, i ≠ j ∧ ⟪F.x z i,F.x z j⟫ = s}

def gap (F : Data) (z : F.S 2) : ℝ :=
  let d := F.d z
  ((d:ℝ)+1)*d*(peak F z - cap d)

def near (F : Data) (X : ℕ → F.S 2) : Prop :=
  (fun n => peak F (X n) - cap (F.d (X n))) =o[atTop]
    (fun n => 1/((F.d (X n):ℝ)+1)^2)

def criterion (F : Data) : Prop :=
  ∀ k : ℕ, (k = 1 ∨ k = 2) → ∀ (X : ℕ → F.S k) (D A K : ℕ → B) (d a b : B),
    scale F X 1 → aligned F X D A K → convergence D A K d a b →
    Tendsto D atTop (𝓝 d) ∧ Tendsto K atTop (𝓝 b) ∧
      (strong D A K d a b ↔ Tendsto (fun n => trace (K n)) atTop (𝓝 (trace b)))

def bounds (F : Data) : Prop :=
  ∀ (X : ℕ → F.S 2) (D A K : ℕ → B) (d a b : B),
    scale F X 1 → aligned F X D A K → convergence D A K d a b →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      1 - trace b - ε ≤ 1/2 * gap F (X n) + ‖A n - a‖^2) ∧
    (strong D A K d a b →
      ((2*(1-trace b):ℝ) : EReal) ≤ liminf (fun n => (gap F (X n) : EReal)) atTop) ∧
    ((∀ᶠ n in atTop, peak F (X n) = rho (F.d (X n)) (2*F.d (X n)+2)) → near F X) ∧
    (near F X →
      Tendsto (fun n => |A n|) atTop (𝓝 (Lp.const 2 (dx.prod dx) (1:ℝ) - b)) ∧
      (strong D A K d a b ↔ trace b = 1))

def sharpness (F : Data) (r : ℝ) : Prop :=
  criterion F ∧ bounds F ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    ∃ (X : ℕ → F.S 2) (D A K : ℕ → B) (d a b : B),
      scale F X 1 ∧ aligned F X D A K ∧ convergence D A K d a b ∧
      admissible 1 1 d a b ∧ trace b = t ∧ strong D A K d a b ∧
      Tendsto (fun n => gap F (X n)) atTop (𝓝 (r*(1-t)))

def sharp (F : Data) := sharpness F 2
def halfGap (F : Data) := sharpness F 1

/-! ## The projection lemma and full nullity -/

def projectionAt (F : Data) (limit : ℝ) : Prop :=
  ∀ {d n m b : ℕ} {s r : ℝ} {x : Family d n} (p : F.P x r m b),
    valid x s → 0 < s → s ≤ 0.01 → b*s ≤ limit →
    ∃ (Y : F.Q p s) (e : Fin ((b+1)/2) ↪ Fin b),
      F.space Y = Submodule.span ℝ (Set.range ((fun i => x (F.labels p (.inr i))) ∘ e))

def projection (F : Data) := projectionAt F 0.01
def relaxed (F : Data) := projectionAt F 0.1

def nullity (F : Data) {d n m b : ℕ} {s r : ℝ} {x : Family d n} {p : F.P x r m b}
    (Y : F.Q p s) : ℕ :=
  finrank ℝ (LinearMap.ker (Fintype.linearCombination ℝ
    (fun j => (F.space Y)ᗮ.starProjection (difference F p j))))

def fullAt (F : Data) (offset : ℕ) : Prop :=
  ∀ {d k m b : ℕ → ℕ} {s r : ℕ → ℝ} {x : ∀ i, Family (d i) (2*d i+k i)}
    (p : ∀ i, F.P (x i) (r i) (m i) (b i)),
    Tendsto d atTop atTop →
    (∀ᶠ i in atTop, valid (x i) (s i) ∧ 1 ≤ k i ∧ 0 < s i ∧ 0 < r i) →
    Tendsto r atTop (𝓝 0) → s =o[atTop] r →
    (fun i => (m i:ℝ)) ~[atTop] (fun i => (d i:ℝ)) →
    Tendsto (fun i => b i * s i) atTop (𝓝 0) →
    Tendsto (fun i => s i * ∑ j, ‖centered F (p i) j‖^2) atTop (𝓝 0) →
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in atTop, Nonempty (F.Q (p i) (s i)) ∧ ∀ Y : F.Q (p i) (s i),
        (k i+offset)/2 ≤ nullity F Y ∧ (1-ε)*Real.sqrt (nullity F Y:ℝ) ≤ d i*s i

def full (F : Data) := fullAt F 1
def roundDown (F : Data) := fullAt F 0

end Kernels

/-! ## Sections 8, 10 and 11 -/

def budget (d k : ℕ) (s : ℝ) :=
  let n : ℝ := (2*d+k : ℕ)
  let top := 1 + n * (s / (1-s))
  (top^4 + (top^3 - 2*k)^((4:ℝ)/3)) / n

def defects {d n : ℕ} (x : Family d n) :=
  ∑ i, Finset.univ.inf' ⟨i,Finset.mem_univ i⟩ (fun j => 1 + ⟪x i,x j⟫)

def pairingBelow (a : ℝ) : Prop :=
  ∀ (d k : ℕ → ℕ) (s : ℕ → ℝ) (x : ∀ i, Family (d i) (2*d i+k i)),
    Tendsto d atTop atTop →
    (∀ᶠ i in atTop, 0 < k i ∧ 0 < s i ∧ s i < 1 ∧ valid (x i) (s i)) →
    let sparse := (fun i => defects (x i)) =o[atTop] (fun i => size (d i))
    let order := (fun i => ((2*d i+k i : ℕ) : ℝ)) ~[atTop] (fun i => 2*(d i:ℝ))
    (limsup (fun i => (budget (d i) (k i) (s i) : EReal)) atTop < 1 → order ∧ sparse) ∧
    (order → ∀ b : ℝ, b < a → (∀ᶠ i in atTop, s i * size (d i) ≤ b) → sparse)

def pairing := pairingBelow (1/2)
def latePairing := pairingBelow (2/3)

def rootCount (k : ℕ) := Real.sqrt (((k+1)/2 : ℕ) : ℝ)

def lowerAt (a : ℝ) : Prop :=
  (∀ (k : ℕ → ℕ) (s : ℕ → ℝ), (∀ᶠ d in atTop, 0 < k d) →
    (∀ᶠ d in atTop, 0 < s d ∧ s d < 1 ∧ ∃ x : Family d (2*d+k d), valid x (s d)) →
    1 ≤ liminf (fun d => (max (d*s d / rootCount (k d))
      (budget d (k d) (s d)) : EReal)) atTop) ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, ∀ k : ℕ, 0 < k →
    (1-ε) * min (rootCount k / d) (1 / (2*size d)) ≤ rho d (2*d+k)) ∧
  (∀ k : ℕ → ℕ, Tendsto (fun d => (k d:ℝ) / Real.sqrt d) atTop atTop →
    (a : EReal) ≤ liminf (fun d => ((size d * rho d (2*d+k d) : ℝ) : EReal)) atTop)

def lower := lowerAt (1/2)
def weakLower := lowerAt (1/4)

def affineAt (r : ℝ) : Prop :=
  ∀ q l : ℕ, 3 ≤ q → IsPrimePow q → 2 ≤ l → l ≤ q →
    let d := l*(q-1)
    let n := l*q+q^2
    let a := 1 / (((q:ℝ)-1) * Real.sqrt l)
    let b := ((q:ℝ)-l) / ((l:ℝ) * ((q:ℝ)-1))
    rho d n ≤ max a b ∧ (b ≤ a → rho (d+1) n ≤ a^2 / (r*a-b))

def affine := affineAt 2
def wrongHeight := affineAt 3

/-! ## Section 12 -/

def capacity (d : ℕ) (s : ℝ) :=
  sSup {n : ℕ | ∃ x : Family d n, valid x s}

def extra (d : ℕ) (s : ℝ) := capacity d s - 2*d
def short (d : ℕ) (s : ℝ) := capacity d s - d

def firstJumps (P : PairPredicate) (step : ℕ) : Prop :=
  (∀ d : ℕ, 0 < d → ∀ s : ℝ, 0 ≤ s → s < 1 → ∀ k : ℕ,
    k ≤ extra d s ↔ rho d (2*d+k) ≤ s) ∧
  (∀ a : ℕ → ℝ, evenLimits a → ∀ (s : ℕ → ℝ) (c : ℝ),
    (∀ᶠ d in atTop, 0 ≤ s d) → Tendsto (fun d : ℕ => (d:ℝ)*s d) atTop (𝓝 c) →
    (∀ h : ℕ, 1 ≤ h → c ≠ a h) →
    ∀ᶠ d in atTop, extra d (s d) = step * Set.ncard {h : ℕ | 1 ≤ h ∧ a h < c}) ∧
  (∀ᶠ d : ℕ in atTop, extra d (cap d) = if ∃ C D : Square (d+1), P C D then 2 else 1)

def jumps (P : PairPredicate) := firstJumps P 2
def single (P : PairPredicate) := firstJumps P 1

/-- The minimization variable here is half the paper's variable u. -/
def minimum (r c : ℝ) :=
  sInf {x : ℝ | 0 ≤ x ∧ 2*c ≤ (2*x)^3 ∧ r ≤ (2*x)^4 + ((2*x)^3 - 2*c)^((4:ℝ)/3)}

def threshold := minimum 2
def raised := minimum 3

def atScale (a : ℝ) (d : ℕ) : ℝ := extra d (a / size d)

def inverseAt (left : ℝ) : Prop :=
  (∀ s : ℕ → ℝ, Tendsto (fun d : ℕ => (d:ℝ)*s d) atTop atTop →
    (∃ b : ℝ, b < 1/2 ∧ ∀ᶠ d in atTop, size d * s d ≤ b) →
    (fun d => (extra d (s d):ℝ)) ~[atTop] (fun d : ℕ => left * ((d:ℝ)*s d)^2)) ∧
  (∀ (k : ℕ → ℕ) (c : ℝ), 0 < c →
    Tendsto (fun d => (k d:ℝ) / size d) atTop (𝓝 c) →
    let u := fun d => size d * rho d (2*d+k d)
    threshold c ≤ liminf u atTop ∧ liminf u atTop ≤ limsup u atTop ∧
      limsup u atTop ≤ if c ≤ 1 then 1/(2-c) else c) ∧
  (∀ a : ℝ, 0 < a → a < 1/2 → atScale a ~[atTop]
    (fun d : ℕ => 2 * a^2 * Real.sqrt d)) ∧
  ((∀ e : ℝ, 0 < e → ∀ᶠ d : ℕ in atTop, (1/2-e) * Real.sqrt d ≤ atScale (1/2) d) ∧
    atScale (1/2) =o[atTop] size) ∧
  (∀ a : ℝ, 1/2 < a → ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ᶠ d in atTop,
    l * size d ≤ atScale a d ∧ atScale a d ≤ u * size d) ∧
  threshold 0 = 1/2 ∧ (∀ c : ℝ, 0 < c → 1/2 < threshold c) ∧
  (∀ c : ℝ, 0 ≤ c → (c/4)^((1:ℝ)/3) ≤ threshold c) ∧
  (∀ c : ℝ, 0 ≤ c → c < 1/2 → |threshold c - 1/2 - c/6| ≤ 7*c^2)

def growing := inverseAt 2
def halfSize := inverseAt 1

end Reference

namespace Reference
open scoped RealInnerProductSpace MatrixOrder Matrix.Norms.Frobenius

/-! ## The reciprocal matrices in Section 4 -/

namespace Reciprocal
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def correction (W : Matrix ι ι ℝ) := CFC.sqrt (1 + W^2) - 1

def remainder (W : Matrix ι ι ℝ) :=
  Matrix.of fun i j => 2 / (Fintype.card ι:ℝ) - correction W i j

def iterate (E W : Matrix ι ι ℝ) :=
  Matrix.of fun i j => E i j * remainder W i j

def model (W : Matrix ι ι ℝ) :=
  let P : Matrix ι ι ℝ := 1 - Matrix.of fun _ _ => (Fintype.card ι:ℝ)⁻¹
  let A := P + correction W
  Matrix.fromBlocks (A-W) (-P) (-P) (A+W)

def input (W : Matrix ι ι ℝ) (a : ℝ) : Prop :=
  let H := correction W
  W.IsSymm ∧ (∀ i, W i i = 0) ∧ (∀ i, ∑ j, W i j = 0) ∧
  (∀ i, H i i = a) ∧ (∀ i j, i ≠ j → H i j + |W i j| ≤ 2/(Fintype.card ι:ℝ))

def equality {d : ℕ} (x y : ι → V d) (C D : Matrix ι ι ℝ) : Prop :=
  let m : ℝ := Fintype.card ι
  let r := m/(m+1)
  let δ := fun i j : ι => if i = j then (1:ℝ) else 0
  (∀ i j, ⟪x i,x j⟫ = r * (δ i j + 1/m - 2*C i j)) ∧
  (∀ i j, ⟪y i,y j⟫ = r * (δ i j + 1/m - 2*D i j)) ∧
  (∀ i j, ⟪x i,y j⟫ = r * (1/m - δ i j))

def construction (P : PairPredicate) (s : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (d : ℕ),
    2 ≤ Fintype.card I → Fintype.card I = d+1 →
    let m : ℝ := Fintype.card I
    (∀ (W : Matrix I I ℝ) (a : ℝ), input W a →
      let q := 1 / (m-1 + m*a)
      a ≤ 2/m ∧ ∃ x y : I → V d,
        Matrix.gram ℝ (Sum.elim x y) = (1/(1-s/m+a)) • model W ∧
        valid (Sum.elim x y) q ∧ (∀ i j, i ≠ j → ⟪x i,y j⟫ = q) ∧
        (a = 2/m ↔ ∃ C D, P C D ∧ W = C-D ∧ C+D = remainder W ∧ equality x y C D)) ∧
    (∀ C D : Matrix I I ℝ, P C D → input (C-D) (2/m) ∧ C+D = remainder (C-D))

def errorAt (r : ℝ) : Prop :=
  ∀ d : ℕ, 10^15 ≤ d →
    let m : ℝ := d+1
    ∀ t : ℝ, 0 ≤ t → t ≤ 1/10^15/m →
    ∀ x : Family d (2*d+2), valid x (cap d + t) →
    ∃ (p : Labels d) (W : Square (d+1)),
      W.IsSymm ∧ (∀ i, ∑ j, W i j = 0) ∧ (∀ i j, |W i j| ≤ 17600/m) ∧
      (∑ i, |(1 + cross x p i i)/2 - cap d|) ≤ (1/2 + 2000000000/m) * (m*d*t) ∧
      ‖Matrix.gram ℝ (x ∘ p) - (1-cap d) • model W‖ ≤ r * min (m^2*t) (Real.sqrt (m*t))

def supported (E C D : Matrix ι ι ℝ) : Prop :=
  (∀ i j, C i j ≠ 0 → E i j = 1) ∧ (∀ i j, D i j ≠ 0 → E i j = -1)

def coloring (P : PairPredicate) (r : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (E : Matrix I I ℝ),
    2 ≤ Fintype.card I → E.IsSymm → (∀ i, E i i = 0) →
    (∀ i j, i ≠ j → E i j = 1 ∨ E i j = -1) →
    (∃! W : Matrix I I ℝ, W.IsSymm ∧ W = iterate E W) ∧
    ∀ W : Matrix I I ℝ, W.IsSymm → W = iterate E W →
      ((∀ i, ∑ j, W i j = 0) ↔ ∃ C D, P C D ∧ supported E C D) ∧
      (∀ C D, P C D → supported E C D →
        C = r • (remainder W + W) ∧ D = r • (remainder W - W))

end Reciprocal

def reciprocalMatrix (P : PairPredicate) := Reciprocal.construction P 1
def changedMatrix (P : PairPredicate) := Reciprocal.construction P 2
def simultaneous := Reciprocal.errorAt 219000
def changedError := Reciprocal.errorAt 21900
def supportTest (P : PairPredicate) := Reciprocal.coloring P (1/2)
def changedSupport (P : PairPredicate) := Reciprocal.coloring P 1

end Reference

namespace Reference
open Filter Asymptotics
open scoped RealInnerProductSpace Topology

def sharpStabilityAt (r : ℝ) : Prop :=
  ∀ {a : ℕ → ℝ} {c ε : ℝ}, Tendsto a atTop (𝓝 c) → c < r → 0 < ε →
    ∀ᶠ d : ℕ in atTop, ∃ (t : ℝ) (x : Family d (2*d+2)),
      0 < t ∧ t ≤ ε/((d:ℝ)+1) ∧ valid x (cap d + t) ∧
      ∀ p : Labels d, a d * (((d:ℝ)+1)*d*t) < ∑ i, |(1 + cross x p i i)/2 - cap d|

def sharpStability := sharpStabilityAt (1/2)
def changedStability := sharpStabilityAt (2/3)

def absoluteAt (r : ℝ) : Prop :=
  ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
    (fun d => (k d:ℝ)) =o[atTop] (fun d : ℕ => (d:ℝ)) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop,
      ∃ u : Family d (d+(k d+1)/2), (∀ i, ⟪u i,u i⟫ = 1) ∧
        ∀ i j, i ≠ j → |⟪u i,u j⟫| ≤ (1+ε) * (Real.sqrt ((k d:ℝ)/r) / d)

def absolute := absoluteAt 2
def changedAbsolute := absoluteAt 3

def unpairedAt (r : ℝ) : Prop :=
  ∀ k : ℕ → ℕ, small k →
    ∃ (s : ℕ → ℝ) (x : ∀ d, Family d (2*d+k d)),
      (∀ᶠ d in atTop, valid (x d) (s d)) ∧
      Tendsto (fun d => size d * s d) atTop (𝓝 (1/2)) ∧
      Tendsto (fun d => defects (x d) / (d:ℝ)) atTop (𝓝 r)

def unpaired := unpairedAt 2
def changedUnpaired := unpairedAt 1

end Reference

namespace Reference
open Filter
open scoped Topology

def secondAt (upper : ℝ) : Prop :=
  ∃ r : ℝ, IsLeast (Kernels.costs 2) r ∧ Real.sqrt 2 < r ∧ r ≤ upper

def kappaTwo := secondAt (3/2)
def changedTwo := secondAt (4/3)

def zeroCenters (h : ℕ) : Set ℝ :=
  {u | ∃ b : Kernels.B, Kernels.admissible h u b 0 0}

def antipodalAt (opt : ℕ → ℕ → ℝ) : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∃ t u : ℝ, IsLeast (Kernels.costs h) t ∧ IsLeast (zeroCenters h) u ∧
    Tendsto (fun n : ℕ => (n:ℝ) * opt n (n+h)) atTop (𝓝 u) ∧
    t ≤ u ∧ (t = u ↔ t ∈ zeroCenters h)

def antipodal := antipodalAt unsigned
def changedAntipodal := antipodalAt rho

end Reference

namespace Reference
open Filter Asymptotics Matrix
open scoped MatrixOrder

/-! ## Appendix A -/

def signSequence {q : ℕ} [NeZero q] (changes last : ℕ) (s : ℕ → ZMod q → ℝ) : Prop :=
  let E t := circulant (s t)
  let q' : ℝ := q
  let X t := trace (E t ^ 3) / q'
  let a := q'^((11:ℝ)/10) / 4
  let err := 10^11 * q' * Real.log q'
  (∀ t ≤ last, (∀ i, s t (-i) = s t i) ∧ s t 0 = 0 ∧ ∀ i, i ≠ 0 → |s t i| = 1) ∧
  (∃ b : ℝ, |b| ≤ 2 ∧ ∀ t ≤ last, ∑ i, s t i = b) ∧
  (∀ t < last, (Finset.univ.filter fun i => s t i ≠ s (t+1) i).card = changes) ∧
  (∀ t ≤ last, ∀ v : EuclideanSpace ℝ (ZMod q),
    ‖WithLp.toLp 2 (E t *ᵥ WithLp.ofLp v)‖ ≤ 20200 * q'^((7:ℝ)/10) * ‖v‖) ∧
  (∀ t ≤ last, ∀ i, i ≠ 0 → |(E t ^ 2) 0 i| ≤ 10^5 * √(Real.log q') * √q') ∧
  |X 0 + a| ≤ err ∧ |X last - a| ≤ err

def pathWith (k : ℕ) : Prop :=
  (fun q : ℕ => 10^11 * (q:ℝ) * Real.log q) =o[atTop] (fun q : ℕ => (q:ℝ)^((11:ℝ)/10)) ∧
    ∀ᶠ q : ℕ in atTop, ∀ [NeZero q], ∃ (t : ℕ) (s : ℕ → ZMod q → ℝ), signSequence k t s

def path := pathWith 4
def changedPath := pathWith 2

def balanceAt (p : ℝ) : Prop :=
  ∀ᶠ q : ℕ in atTop, ∀ [NeZero q] (t : ℕ) (s : ℕ → ZMod q → ℝ), signSequence 4 t s →
    ∃ j ≤ t, ∃ (u : ZMod q → ℝ) (b : ℝ),
      let A := circulant u
      let H := CFC.sqrt (1 + A^2) - 1
      A.IsSymm ∧ A = Matrix.of (fun x y =>
        (circulant (s j)) x y * (2 / (Fintype.card (ZMod q):ℝ) - H x y)) ∧
      (∀ x, ∑ y, A x y = b) ∧ |b| ≤ 10^11 * √(Real.log q) / (q:ℝ)^p

def balanced := balanceAt (3/2)
def changedBalance := balanceAt (1/2)

end Reference
