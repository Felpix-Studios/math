import GraphSphericity.Odd.Defs

/-! # The matching threshold and the two row costs -/
noncomputable section
namespace GS.Loss
open GS.Odd

def φ₀ (p r : ℝ) := A p - 1 - (A p + r)^2 / 8
def φ₁ (p r : ℝ) := A p - 1 - 2*r^2 - (A p - 2*r)^2 / 4
def f (p : ℝ) := φ₁ p (C p ^ 2)
def T (p : ℝ) := 6 - 49.5*p - 109*p^2
def D (p : ℝ) := 7/15 + 1.95*p + 5*p^2
def H (p : ℝ) := 9/8 + 9*p

variable {p : ℝ}

lemma threshold_sq (hp : 0 < p) (_h12 : p ≤ 1/12) :
    0 < b p - p ∧ C p * (1+p)/2 < (b p - p)^2 := by
  unfold b C
  constructor
  · linarith
  · linarith only [hp,sq_nonneg p]

lemma threshold (hp : 0 < p) (h12 : p ≤ 1/12) :
    p + Real.sqrt (C p * (1+p)/2) < b p := by
  obtain ⟨hb,hs⟩ := threshold_sq hp h12
  have hC : 0 ≤ C p * (1+p)/2 := by unfold C; positivity
  exact lt_sub_iff_add_lt'.mp ((Real.sqrt_lt hC hb.le).mpr hs)

lemma b_pos (hp : 0 < p) : 0 < b p := by unfold b; positivity
lemma H_pos (hp : 0 < p) : 0 < H p := by unfold H; positivity
lemma D_lower (hp : 0 < p) : 7/15 ≤ D p := by
  unfold D
  linarith only [hp,sq_nonneg p]

/-- The two quadratics are minimized separately in the squared row norm h. -/
lemma row_quadratics (p r h : ℝ) :
    max (φ₀ p r) (φ₁ p r) ≤
      (h-1)^2 - ν p * (h-1) + max (h*(h-r)) (2*r*(h-r)) := by
  apply max_le
  · refine le_trans ?_ (add_le_add le_rfl (le_max_left _ _))
    unfold φ₀ A ν
    linarith only [sq_nonneg (4*h - (4+22*p+r))]
  · refine le_trans ?_ (add_le_add le_rfl (le_max_right _ _))
    unfold φ₁ A ν
    linarith only [sq_nonneg (h - (4+22*p)/2 + r)]

/-- A positive leading coefficient and a strictly negative discriminant. -/
lemma quadratic_pos {a b c : ℝ} (ha : 0 < a) (hd : 0 < 4*a*c - b^2) (x : ℝ) :
    0 < c + b*x + a*x^2 := by
  apply pos_of_mul_pos_right _ ha.le
  linarith only [hd,sq_nonneg (2*a*x+b)]

end GS.Loss
