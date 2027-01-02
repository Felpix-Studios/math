import EndStatement

/-!
# Statements from the paper

The definitions here are propositions. The proofs are in GraphSphericity.
All graphs use the simple graph type of Mathlib.
-/

noncomputable section
namespace PaperStatements
open EndStatement
open scoped RealInnerProductSpace

def Theorem_1_1 : Prop :=
  ∀ N : ℕ, 2 ≤ N →
    let a := N/2
    let b := (N+1)/2
    IsGreatest (Set.range (fun G : SimpleGraph (Fin N) => sphericity G))
        (sphericity (biclique a b)) ∧
      sphericity (biclique a b) = a - 1 + (b+1)/2 ∧
      a - 1 + (b+1)/2 = N - (N+5)/4

def Theorem_1_2 : Prop := OddBound

def StrictEquivalence : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (d : ℕ), Strict G d ↔ Represents G d

def Attainment : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    IsLeast {d : ℕ | Represents G d} (sphericity G) ∧
    IsLeast {d : ℕ | Strict G d} (sphericity G)

def Upper : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V), 2 ≤ Fintype.card V →
    Strict G (bound (Fintype.card V))

def Lower : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ d : ℕ, Represents (biclique (N/2) ((N+1)/2)) d → bound N ≤ d

/-- An induced copy on any 4k+2 labels suffices. The injection
allows the exceptional vertex to be anywhere. -/
def Extension : Prop :=
  ∀ k : ℕ, ∀ G : SimpleGraph (Fin (4*k+3)),
    ∀ f : (Fin (2*k+1) ⊕ Fin (2*k+1)) → Fin (4*k+3), Function.Injective f →
      (∀ i j, G.Adj (f i) (f j) ↔ (biclique (2*k+1) (2*k+1)).Adj i j) →
        sphericity G = bound (4*k+3)

/-- Lemma 3.1, using spatial coordinates relative to the starting time axis. -/
def Lemma_3_1 : Prop :=
  ∀ {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (y : ι → E) (t : ι → ℝ),
    (∀ i j, i ≠ j → ⟪y i,y j⟫ < t i * t j) →
    ∀ w : E, ‖w‖ < 1 → (∀ i, ⟪w,y i⟫ ≤ t i) →
    ∃ v : E, ‖v‖ < 1 ∧ ∀ i, 0 ≤ (t i - ⟪v,y i⟫) / Real.sqrt (1-‖v‖^2) ∧
      (t i - ⟪v,y i⟫) / Real.sqrt (1-‖v‖^2) ≤ max 0 (t i)

def Lemma_3_2 : Prop :=
  ∀ p q D : ℕ, 0 < p → 0 < q → D+3 ≤ p+q → Strict (biclique p q) D →
    Projection p q D ∨ Projection q p D

def CodeDimension : Prop :=
  ∀ d q : ℕ, ∀ x : Fin q → Space d, (∀ i, ⟪x i,x i⟫ = 1) →
    (∀ i j, i ≠ j → ⟪x i,x j⟫ < 1 / (q:ℝ)) → (q+1)/2 ≤ d

def OneVertex : Prop := ∀ G : SimpleGraph (Fin 1), sphericity G = 0

/-- Each unordered pair receives its own short or long designation.
The diagonal of the assignment is ignored. -/
def Dichotomy : Prop :=
  ∀ N : ℕ, 2 ≤ N → IsLeast {d : ℕ | ∀ c : Sym2 (Fin N) → Bool,
    ∃ x : Fin N → Space d, Function.Injective x ∧
      ∀ i j, i ≠ j → (c s(i,j) = true → dist (x i) (x j) < 1) ∧
        (c s(i,j) = false → 1 < dist (x i) (x j))} (bound N)

open scoped Classical in
/-- Lemma 2.1. A bijection specifies both the disjoint pairs and the
remaining singletons. The conclusion includes distinct sites. -/
def Lemma_2_1 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (m : ℕ)
    (p : Fin m → Bool → V) (S : Finset V) (e : ((Fin m × Bool) ⊕ ↥S) ≃ V),
    (∀ i b, e (.inl (i,b)) = p i b) → (∀ x, e (.inr x) = x.val) →
    let σ := fun x y => if G.Adj x y then (1:ℝ) else -1
    let tri := fun x y z => σ x y * σ x z * σ y z
    let conflict := fun i j =>
      (∀ c, tri (p i false) (p i true) (p j c) = -1) ∧
      (∀ b, tri (p j false) (p j true) (p i b) = -1)
    let a := fun i (b : Bool) => if b then -σ (p i false) (p i true) else 1
    ∀ (h : ℕ) (r : Fin m → Bool → ℝ),
      (∀ i j : Fin m, i.val < h → j < i → conflict i j →
        0 < σ (p i false) (p j false) *
          (-(∑ b, ∑ c, a i b * a j c * (r i b + r j c)))) →
      (∀ i : Fin m, h ≤ i.val →
        (Finset.univ.filter fun j => j < i ∧ conflict i j).card ≤
          (S.filter fun x => tri (p i false) (p i true) x = 1).card) →
      Strict G (Fintype.card V - m)

open Matrix in
/-- The weighted cut in Section 4, for both blocks of a single partition. -/
def WeightedCut : Prop :=
  ∀ {ι : Type} [Fintype ι] (t : ℝ) (P : Matrix ι ι ℝ), P.IsSymm →
    (∀ i j, 0 ≤ P i j) → (∀ i, P i i = 0) →
    (∀ a : ι → ℝ, a ⬝ᵥ P.mulVec a ≤ t * (a ⬝ᵥ a)) →
    ∃ f : ι → Bool, ∀ b : Bool, ∀ a : {i // f i = b} → ℝ,
      a ⬝ᵥ (P.submatrix Subtype.val Subtype.val).mulVec a ≤ t/2 * (a ⬝ᵥ a)

/-- Lemma 4.1 in a form that needs only the trace estimate, entry bounds
and a matching. The matrix need not have been obtained from a code. -/
def Lemma_4_1 : Prop :=
  ∀ d M m : ℕ, ∀ p : ℝ, 0 < p → p ≤ 1/12 → 2*(d:ℝ)*p = 1 →
    let C := 1+2*p
    let b := 17/24+33*p/16
    let ν := 2+22*p
    let L := 2+p
    let v := 1+2*p*L
    let α := 3/2+p+14*p^2
    let F := fun u : ℝ => (u^2-1)^2 - ν*(u^2-1)
    let E := F L + d*F v + α*(d + L^3 - d*v^3)
    ∀ P : Matrix (Fin (2*d+1)) (Fin (2*d+1)) ℝ, P.IsSymm →
      (∀ i j, 0 ≤ P i j) → (∀ i j, P i j ≤ C) →
      ((P*P-1)*(P*P-1) - ν • (P*P-1)).trace ≤ E →
      ∀ e : ((Fin M ⊕ Fin M) ⊕ Fin m) ≃ Fin (2*d+1),
        let x := fun i => e (.inl (.inl i))
        let y := fun i => e (.inl (.inr i))
        let c := fun i => P (x i) (y i)
        (∀ i, b ≤ c i) → (∀ i j, P (x i) j ≤ c i) →
        (∀ i j, P (y i) j ≤ c i) → (∀ i j, P (e (.inr i)) j < b) →
        let B := ∑ i, (C / c i - 1)
        let H := 9/8+9*p
        let T := 6-49.5*p-109*p^2
        let D := 7/15+1.95*p+5*p^2
        2*H*B ≤ T-m*D ∧ m ≤ 11 ∧ (m:ℝ)*p < 1

end PaperStatements
