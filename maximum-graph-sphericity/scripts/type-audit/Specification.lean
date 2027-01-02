import Mathlib

/-!
# Independent graph and spherical code specifications

Only Mathlib is imported. Each comparison has a second version with
a changed threshold, dimension, graph, domain or condition on sites.
-/

noncomputable section
namespace Reference
open scoped RealInnerProductSpace

/-! ## Sites and sphericity -/

abbrev Point (r : ℕ) := EuclideanSpace ℝ (Fin r)
abbrev extraAxis (r : ℕ) := Point (r+1)

def sites {V : Type} (edge : ℝ → Prop) (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ z : V → Point r, Function.Injective z ∧
    ∀ a b, a ≠ b → (G.Adj a b ↔ edge (dist (z a) (z b)))

def closed {V : Type} (G : SimpleGraph V) := sites (· ≤ 1) G
def openEdge {V : Type} (G : SimpleGraph V) := sites (· < 1) G

def separated {V : Type} (long : ℝ → Prop) (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ z : V → Point r, Function.Injective z ∧ ∀ a b, a ≠ b →
    (G.Adj a b → dist (z a) (z b) < 1) ∧ (¬ G.Adj a b → long (dist (z a) (z b)))

def strict {V : Type} (G : SimpleGraph V) := separated (1 < ·) G
def weakNonedge {V : Type} (G : SimpleGraph V) := separated (1 ≤ ·) G

def dim {V : Type} (G : SimpleGraph V) := sInf {r : ℕ | closed G r}
def collisions {V : Type} (G : SimpleGraph V) :=
  sInf {r : ℕ | ∃ z : V → Point r, ∀ a b, a ≠ b → (G.Adj a b ↔ dist (z a) (z b) ≤ 1)}

def answer (n : ℕ) := n - (n+5)/4
def shifted (n : ℕ) := n - (n+4)/4

def bipartite (a b : ℕ) := completeBipartiteGraph (Fin a) (Fin b)
def twoCliques (a b : ℕ) := (bipartite a b)ᶜ

/-! ## The extremal problem -/

def largestFrom (start : ℕ) : Prop :=
  ∀ n : ℕ, start ≤ n →
    IsGreatest (Set.range (fun G : SimpleGraph (Fin n) => dim G)) (answer n)

def largest := largestFrom 2
def skipTwo := largestFrom 3

def balanced : Prop :=
  ∀ n : ℕ, 2 ≤ n → dim (bipartite (n/2) ((n+1)/2)) = answer n

def roundDown : Prop :=
  ∀ n : ℕ, 2 ≤ n → dim (bipartite (n/2) (n/2)) = answer n

def universal : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    IsLeast {r : ℕ | ∀ G : SimpleGraph (Fin n), strict G r} (answer n)

def closedOnly : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    IsLeast {r : ℕ | ∀ G : SimpleGraph (Fin n), closed G r} (answer n)

/-! ## The odd code bound and the projection used for bicliques -/

def signed {d : ℕ} {I : Type} (z : I → Point d) (s : ℝ) : Prop :=
  (∀ a, ⟪z a,z a⟫ = 1) ∧ ∀ a b, a ≠ b → ⟪z a,z b⟫ ≤ s

def absolute {d : ℕ} {I : Type} (z : I → Point d) (s : ℝ) : Prop :=
  (∀ a, ⟪z a,z a⟫ = 1) ∧ ∀ a b, a ≠ b → |⟪z a,z b⟫| ≤ s

def oddTest (cmp : ℝ → ℝ → Prop) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ z : Fin (2*r+1) → Point r, (∀ a, ⟪z a,z a⟫ = 1) →
    ∃ a b, a ≠ b ∧ cmp (1 / ((2*r+1 : ℕ) : ℝ)) ⟪z a,z b⟫

def odd := oddTest (· < ·)
def allowTie := oddTest (· ≤ ·)

def projectTo (a b r : ℕ) (limit : ℝ) : Prop :=
  ∃ z : Fin b → Point (r+1-a), (∀ i, ⟪z i,z i⟫ = 1) ∧
    ∀ i j, i ≠ j → ⟪z i,z j⟫ < limit

def projection (a b r : ℕ) := projectTo a b r (1 / ((a:ℝ)+1))
def largerCap (a b r : ℕ) := projectTo a b r (1 / (a:ℝ))

/-! ## The formula, strict representations and extremizers -/

def formulaWith (offset : ℕ) : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let small := n/2
    let large := (n+1)/2
    let value := dim (bipartite small large)
    let target := small - 1 + (large+offset)/2
    IsGreatest (Set.range (fun G : SimpleGraph (Fin n) => dim G)) value ∧
      value = target ∧ target = answer n

def formula := formulaWith 1
def wrongRounding := formulaWith 0

def equivalence : Prop :=
  ∀ {I : Type} [Fintype I] (G : SimpleGraph I) (r : ℕ), strict G r ↔ closed G r

def oneWay : Prop :=
  ∀ {I : Type} [Fintype I] (G : SimpleGraph I) (r : ℕ), strict G r → closed G r

def least : Prop :=
  ∀ {I : Type} [Fintype I] (G : SimpleGraph I),
    IsLeast {r | closed G r} (dim G) ∧ IsLeast {r | strict G r} (dim G)

def noStrictWitness : Prop :=
  ∀ {I : Type} [Fintype I] (G : SimpleGraph I),
    IsLeast {r | closed G r} (dim G) ∧ IsLeast {r | closed G r} (dim G)

def allStrict : Prop :=
  ∀ {I : Type} [Fintype I] (G : SimpleGraph I), 2 ≤ Fintype.card I →
    strict G (answer (Fintype.card I))

def allClosed : Prop :=
  ∀ {I : Type} [Fintype I] (G : SimpleGraph I), 2 ≤ Fintype.card I →
    closed G (answer (Fintype.card I))

def lowerAt (offset : ℕ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ r : ℕ, closed (bipartite (n/2) ((n+1)/2)) r →
    n - (n+offset)/4 ≤ r

def minimum := lowerAt 5
def oneLess := lowerAt 6

def added (rel : Prop → Prop → Prop) : Prop :=
  ∀ k : ℕ, ∀ G : SimpleGraph (Fin (4*k+3)),
    let n := 2*k+1
    ∀ e : (Fin n ⊕ Fin n) → Fin (4*k+3), Function.Injective e →
      (∀ x y, rel (G.Adj (e x) (e y)) ((bipartite n n).Adj x y)) →
        dim G = answer (4*k+3)

def induced := added Iff
def subgraph := added (fun x y => y → x)

/-! ## Projection and its dimension consequence -/

def moveWith (cmp : ℝ → ℝ → Prop) : Prop :=
  ∀ {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [Fintype I] (z : I → H) (s : I → ℝ),
    (∀ i j, i ≠ j → ⟪z i,z j⟫ < s i * s j) →
    ∀ a : H, ‖a‖ < 1 → (∀ i, ⟪a,z i⟫ ≤ s i) →
    ∃ b : H, ‖b‖ < 1 ∧ ∀ i,
      let t := (s i - ⟪b,z i⟫) / Real.sqrt (1-‖b‖^2)
      cmp 0 t ∧ t ≤ max 0 (s i)

def move := moveWith (· ≤ ·)
def positiveTime := moveWith (· < ·)

def reduceWith (drop : ℕ) : Prop :=
  ∀ m n r : ℕ, 0 < m → 0 < n → r+drop ≤ m+n → strict (bipartite m n) r →
    projection m n r ∨ projection n m r

def reduce := reduceWith 3
def dropTwo := reduceWith 2

def needAxes (offset : ℕ) : Prop :=
  ∀ r n : ℕ, ∀ z : Fin n → Point r, (∀ a, ⟪z a,z a⟫ = 1) →
    (∀ a b, a ≠ b → ⟪z a,z b⟫ < 1 / (n:ℝ)) → (n+offset)/2 ≤ r

def axes := needAxes 1
def floorAxes := needAxes 0

def single : Prop := ∀ G : SimpleGraph (Fin 1), dim G = 0
def oneAxis : Prop := ∀ G : SimpleGraph (Fin 1), dim G = 1


/-! ## Assignments to unordered pairs and the criterion for sharing axes -/

def classifyPairs (short : ℝ → Prop) (n r : ℕ) : Prop :=
  ∀ c : Sym2 (Fin n) → Bool, ∃ z : Fin n → Point r, Function.Injective z ∧
    ∀ a b, a ≠ b → (c s(a,b) = true → short (dist (z a) (z b))) ∧
      (c s(a,b) = false → 1 < dist (z a) (z b))

def dichotomy : Prop :=
  ∀ n : ℕ, 2 ≤ n → IsLeast {r | classifyPairs (· < 1) n r} (answer n)

def boundaryShort : Prop :=
  ∀ n : ℕ, 2 ≤ n → IsLeast {r | classifyPairs (· ≤ 1) n r} (answer n)

section
open scoped Classical
variable {I : Type} {m : ℕ} (G : SimpleGraph I) (ends : Fin m → Bool → I)

def sign (x y : I) : ℝ := if G.Adj x y then 1 else -1

def triangle (a b c : I) := sign G a b * sign G a c * sign G b c

abbrev negative (i j : Fin m) : Prop :=
  ∀ s, triangle G (ends i false) (ends i true) (ends j s) = -1

abbrev clash (i j : Fin m) := negative G ends i j ∧ negative G ends j i

def factor (i : Fin m) (s : Bool) : ℝ :=
  if s then -sign G (ends i false) (ends i true) else 1

def displacement (r : Fin m → Bool → ℝ) (i j : Fin m) :=
  sign G (ends i false) (ends j false) *
    (-(∑ s, ∑ t, factor G ends i s * factor G ends j t * (r i s + r j t)))

def shareAxes (cmp : ℝ → ℝ → Prop) : Prop :=
  ∀ {V : Type} [Fintype V] (g : SimpleGraph V) (k : ℕ)
    (p : Fin k → Bool → V) (singletons : Finset V)
    (e : ((Fin k × Bool) ⊕ ↥singletons) ≃ V),
    (∀ i s, e (.inl (i,s)) = p i s) → (∀ a, e (.inr a) = a.val) →
    ∀ (h : ℕ) (r : Fin k → Bool → ℝ),
      (∀ i j : Fin k, i.val < h → j < i → clash g p i j →
        cmp 0 (displacement g p r i j)) →
      (∀ i : Fin k, h ≤ i.val →
        (Finset.univ.filter fun j => j < i ∧ clash g p i j).card ≤
          (singletons.filter fun a => triangle g (p i false) (p i true) a = 1).card) →
      strict g (Fintype.card V - k)

def pairCriterion := shareAxes (· < ·)
def zeroDisplacement := shareAxes (· ≤ ·)

end

/-! ## Weighted cuts and the pair loss estimate -/

open Matrix

def rayleigh {I : Type} [Fintype I] (W : Matrix I I ℝ) (t : ℝ) : Prop :=
  ∀ x : I → ℝ, x ⬝ᵥ W.mulVec x ≤ t * (x ⬝ᵥ x)

def cutAt (divisor : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (t : ℝ) (W : Matrix I I ℝ), W.IsSymm →
    (∀ i j, 0 ≤ W i j) → (∀ i, W i i = 0) → rayleigh W t →
    ∃ side : I → Bool, ∀ b : Bool,
      let select : {i // side i = b} → I := Subtype.val
      rayleigh (W.submatrix select select) (t/divisor)

def halving := cutAt 2
def thirds := cutAt 3

def quartic (p x : ℝ) := (x^2-1)^2 - (2+22*p)*(x^2-1)

def traceLimit (d : ℕ) (p : ℝ) :=
  let top := 2+p
  let mean := 1+2*p*top
  quartic p top + d*quartic p mean + (3/2+p+14*p^2)*(d + top^3 - d*mean^3)

def traceCost {I : Type} [Fintype I] [DecidableEq I] (W : Matrix I I ℝ) (p : ℝ) :=
  let Q := W*W-1
  (Q*Q - (2+22*p) • Q).trace

def lossWith (linear : ℝ) : Prop :=
  ∀ d k m : ℕ, ∀ p : ℝ, 0 < p → p ≤ 1/12 → 2*(d:ℝ)*p = 1 →
    let cap := 1+2*p
    let cutoff := 17/24+33*p/16
    ∀ W : Matrix (Fin (2*d+1)) (Fin (2*d+1)) ℝ, W.IsSymm →
      (∀ i j, 0 ≤ W i j) → (∀ i j, W i j ≤ cap) →
      traceCost W p ≤ traceLimit d p →
      ∀ labels : ((Fin k ⊕ Fin k) ⊕ Fin m) ≃ Fin (2*d+1),
        let left := fun i => labels (.inl (.inl i))
        let right := fun i => labels (.inl (.inr i))
        let strength := fun i => W (left i) (right i)
        (∀ i, cutoff ≤ strength i) → (∀ i j, W (left i) j ≤ strength i) →
        (∀ i j, W (right i) j ≤ strength i) → (∀ i j, W (labels (.inr i)) j < cutoff) →
        2*(9/8+9*p)*(∑ i, (cap / strength i - 1)) ≤
          6-49.5*p-109*p^2 - m*(7/15+linear*p+5*p^2) ∧ m ≤ 11 ∧ (m:ℝ)*p < 1

def pairLoss := lossWith 1.95
def changedBaseline := lossWith 1.96

end Reference
