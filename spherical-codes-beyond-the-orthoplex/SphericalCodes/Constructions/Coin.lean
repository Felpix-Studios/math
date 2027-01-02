import Mathlib

/-!
# A finite sign variance bound

Average a function of independent fair signs in one coordinate.
The squared norm lost is one quarter of the expected squared change
on flipping that coordinate. Averaging cannot enlarge any of the
other squared changes.
-/

noncomputable section
namespace SC.Constructions
open scoped BigOperators

variable {I : Type} [DecidableEq I]

abbrev Coins (I : Type) := I → Bool

def turn (i : I) (ω : Coins I) : Coins I := fun j ↦ if j = i then !(ω j) else ω j

@[simp] lemma turn_turn (i : I) (ω : Coins I) : turn i (turn i ω) = ω := by
  ext j
  by_cases h : j = i <;> simp [turn, h]

lemma turn_comm (i j : I) (ω : Coins I) : turn i (turn j ω) = turn j (turn i ω) := by
  ext k
  by_cases h : k = i <;> by_cases g : k = j <;> simp [turn, h, g] <;> grind

private lemma turn_constant (f : Coins I → ℝ) (h : ∀ i ω, f (turn i ω) = f ω)
    (S : Finset I) (ω η : Coins I) (hs : ∀ i ∉ S, ω i = η i) : f ω = f η := by
  induction S using Finset.induction_on generalizing ω with
  | empty => exact congrArg f (funext (fun i ↦ hs i (by simp)))
  | @insert i s hi ih =>
    by_cases he : ω i = η i
    · apply ih
      intro j hj
      by_cases hj' : j = i
      · exact hj' ▸ he
      · exact hs j (by simp [hj, hj'])
    · rw [← h i ω]
      apply ih
      intro j hj
      by_cases hj' : j = i
      · subst j
        simp [turn]
        cases hw : ω i <;> cases hv : η i <;> simp_all
      · rw [turn, if_neg hj']
        exact hs j (by simp [hj, hj'])

variable [Fintype I]

lemma turn_expect (i : I) (f : Coins I → ℝ) : (𝔼 ω, f (turn i ω)) = 𝔼 ω, f ω :=
  Fintype.expect_equiv (Function.Involutive.toPerm (turn i) (turn_turn i)) _ _ (fun _ ↦ rfl)

private def blur (i : I) (f : Coins I → ℝ) (ω : Coins I) :=
  (f ω + f (turn i ω)) / 2

private lemma blur_expect (i : I) (f : Coins I → ℝ) : (𝔼 ω, blur i f ω) = 𝔼 ω, f ω := by
  simp only [blur, ← Finset.expect_div, Finset.expect_add_distrib, turn_expect]
  ring

private lemma blur_sq (i : I) (f : Coins I → ℝ) :
    (𝔼 ω, f ω ^ 2) = (𝔼 ω, blur i f ω ^ 2) + (𝔼 ω, (f (turn i ω) - f ω)^2) / 4 := by
  calc
    _ = (𝔼 ω, ((f ω)^2 + (f (turn i ω))^2) / 2) := by
      rw [← Finset.expect_div, Finset.expect_add_distrib, turn_expect i (fun w ↦ f w ^ 2)]
      ring
    _ = _ := by
      rw [Finset.expect_div, ← Finset.expect_add_distrib]
      exact Finset.expect_congr rfl fun _ _ ↦ by unfold blur; ring

private lemma blur_contract (i j : I) (f : Coins I → ℝ) :
    (𝔼 ω, (blur i f (turn j ω) - blur i f ω)^2) ≤ 𝔼 ω, (f (turn j ω) - f ω)^2 := by
  let D (ω : Coins I) := f (turn j ω) - f ω
  calc
    _ ≤ 𝔼 ω, (D ω ^ 2 + D (turn i ω)^2)/2 := by
      apply Finset.expect_le_expect
      intro ω _
      simp only [D, blur, turn_comm i j ω]
      nlinarith only [sq_nonneg (f (turn j ω) - f ω - (f (turn j (turn i ω)) - f (turn i ω)))]
    _ = 𝔼 ω, D ω ^ 2 := by
      rw [← Finset.expect_div, Finset.expect_add_distrib, turn_expect i (fun w ↦ D w ^ 2)]
      ring

private lemma variance_subset (S : Finset I) (f : Coins I → ℝ)
    (h : ∀ i ∉ S, ∀ ω, f (turn i ω) = f ω) :
    (𝔼 ω, f ω ^ 2) ≤ (𝔼 ω, f ω)^2 + (∑ i ∈ S, 𝔼 ω, (f (turn i ω) - f ω)^2) / 4 := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have he : f = fun _ ↦ f (fun _ ↦ false) := by
      ext ω
      exact turn_constant f (fun i ↦ h i (by simp)) Finset.univ _ _ (by simp)
    rw [he]
    simp
  | @insert i S hi ih =>
    have hb (j : I) (hj : j ∉ S) (ω : Coins I) : blur i f (turn j ω) = blur i f ω := by
      by_cases he : j = i
      · subst j
        simp [blur, add_comm]
      · have he' := h j (by simp [he, hj])
        simp only [blur, turn_comm i j, he']
    have h₁ := ih _ hb
    rw [blur_expect] at h₁
    have h₂ := Finset.sum_le_sum (s := S) (fun j _ ↦ blur_contract i j f)
    rw [blur_sq i f, Finset.sum_insert hi]
    linarith only [h₁, h₂]

theorem coin_variance (f : Coins I → ℝ) :
    (𝔼 ω, f ω ^ 2) ≤ (𝔼 ω, f ω)^2 + (𝔼 ω, ∑ i, (f (turn i ω) - f ω)^2) / 4 := by
  rw [Finset.expect_sum_comm]
  exact variance_subset _ _ (by simp)

end SC.Constructions
