import EndStatement

/-! # Signs and the hypotheses for sharing axes -/

noncomputable section
namespace GS.Axes
open EndStatement

section
variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]

def sign (x y : V) : ℝ := if G.Adj x y then 1 else -1

def triangle (x y z : V) := sign G x y * sign G x z * sign G y z

def conflict (u v : Bool → V) : Prop :=
  (∀ c, triangle G (u false) (u true) (v c) = -1) ∧
  (∀ b, triangle G (v false) (v true) (u b) = -1)

instance (u v : Bool → V) : Decidable (conflict G u v) := by
  unfold conflict
  infer_instance

def a (u : Bool → V) (b : Bool) : ℝ := if b then -sign G (u false) (u true) else 1

def residual (u v : Bool → V) (r t : Bool → ℝ) :=
  -∑ b, ∑ c, a G u b * a G v c * (r b + t c)

end

/-- The strict inequalities in Lemma 2.1 before separating coincident sites. -/
def PairLemma : Prop :=
  ∀ {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (p : Fin m → Bool → V) (S : Finset V) (e : ((Fin m × Bool) ⊕ ↥S) ≃ V)
    (_ep : ∀ i b, e (.inl (i,b)) = p i b) (_es : ∀ x, e (.inr x) = x.val)
    (h : ℕ) (r : Fin m → Bool → ℝ)
    (_hr : ∀ i j : Fin m, i.val < h → j < i → conflict G (p i) (p j) →
      0 < sign G (p i false) (p j false) * residual G (p i) (p j) (r i) (r j))
    (_hf : ∀ i : Fin m, h ≤ i.val →
      (Finset.univ.filter fun j => j < i ∧ conflict G (p i) (p j)).card ≤
        (S.filter fun x => triangle G (p i false) (p i true) x = 1).card),
    ∃ x : V → Space (m+S.card), ∀ i j, i ≠ j →
      (G.Adj i j → dist (x i) (x j) < 1) ∧ (¬G.Adj i j → 1 < dist (x i) (x j))

end GS.Axes
