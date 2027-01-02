import SphericalCodes.Fixed.Setup

/-!
# A simultaneous partition for bounded arrays

The test on the right can be chosen separately on each cell on the left.
A failing test decreases the squared residual by a fixed amount after
a finite refinement. A single partition suffices, with no passage to an
infinite probability space.
-/

noncomputable section
open scoped BigOperators Classical
open Finset
namespace SC.Fixed

section Average

variable {I : Type} [Fintype I] [Nonempty I]

omit [Nonempty I] in
lemma avg_mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) :
    (𝔼 i, f i) ≤ 𝔼 i, g i := expect_le_expect fun i _ => h i

lemma avg_bound {f : I → ℝ} {b : ℝ} (h : ∀ i, f i ≤ b) :
    (𝔼 i, f i) ≤ b := expect_le univ_nonempty fun i _ => h i

lemma avg_abs_bound {f : I → ℝ} {b : ℝ} (h : ∀ i, |f i| ≤ b) :
    |𝔼 i, f i| ≤ b := (abs_expect_le _ _).trans (avg_bound h)

lemma avg_abs_le_one (f : I → ℝ) (h : (𝔼 i, f i ^ 2) ≤ 1) :
    (𝔼 i, |f i|) ≤ 1 := by
  have h' := expect_mul_sq_le_sq_mul_sq univ (fun i => |f i|) (fun _ => (1:ℝ))
  simp [sq_abs] at h'
  nlinarith

end Average

namespace Energy

private theorem discretize (r : ℝ) (hr : 0 < r) :
    ∃ (Q : Type) (_ : Fintype Q) (q : ℝ → Q) (v : Q → ℝ),
      ∀ x : ℝ, (v (q x))^2 ≤ x^2 ∧ |x - v (q x)| ≤ r * (1 + x^2) := by
  let n := ⌊r⁻¹ / r⌋₊ + 1
  let k (x : ℝ) : Fin n :=
    if h : |x| ≤ r⁻¹ then ⟨⌊|x| / r⌋₊, Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right h hr.le))⟩ else ⟨0, Nat.succ_pos _⟩
  let q (x : ℝ) := (decide (0 ≤ x), k x)
  let v (s : Bool × Fin n) := sign s.1 * (s.2.val : ℝ) * r
  refine ⟨Bool × Fin n, inferInstance, q, v, ?_⟩
  intro x
  by_cases h : |x| ≤ r⁻¹
  · have h₁ := (le_div_iff₀ hr).mp
      (Nat.floor_le (div_nonneg (abs_nonneg x) hr.le))
    have h₂ := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (|x| / r))
    have h₃ : 0 ≤ (⌊|x| / r⌋₊ : ℝ) * r := by positivity
    have h₄ : 0 ≤ r * x^2 := by positivity
    simp only [v, q, k, dif_pos h]
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx] at h₁ h₂ h₃
      simp [sign, hx, abs_of_nonneg hx, abs_le]
      constructor <;> [nlinarith; constructor <;> nlinarith]
    · rw [abs_of_neg (not_le.mp hx)] at h₁ h₂ h₃
      simp [sign, hx, abs_of_neg (not_le.mp hx), abs_le]
      constructor <;> [nlinarith; constructor <;> nlinarith]
  · have hx := (inv_lt_iff_one_lt_mul₀ hr).mp (lt_of_not_ge h)
    have he := mul_le_mul_of_nonneg_right hx.le (abs_nonneg x)
    rw [mul_comm |x| r, mul_assoc, ← sq, sq_abs] at he
    simp [v, q, k, h, sq_nonneg]
    linarith

variable {I P : Type} [Fintype I] [Nonempty I]

/-- Each column test has zero mean on all cells. -/
def Vanishes (L : I → P) (z : I → ℝ) : Prop :=
  ∀ g : P → ℝ, (𝔼 j, g (L j) * z j) = 0

/-- Orthogonal tests may depend on the row cell. -/
def Regular (B : Bool → I → I → ℝ) (L : I → P) (η : ℝ) : Prop :=
  ∀ (a : Bool) (u : I → ℝ) (z : P → I → ℝ), (𝔼 i, u i ^ 2) ≤ 1 →
    (∀ s, (𝔼 j, z s j ^ 2) ≤ 1) → (∀ s, Vanishes L (z s)) →
    (𝔼 i, u i * (𝔼 j, B a i j * z (L i) j)) ≤ η

private def energy (B : Bool → I → I → ℝ) (L : I → P) (D : Bool → I → P → ℝ) :=
  ∑ a, 𝔼 i, 𝔼 j, (B a i j - D a i (L j))^2

private lemma clip (M x y : ℝ) (hx : |x| ≤ M) :
    |max (-M) (min M y)| ≤ M ∧ (x - max (-M) (min M y))^2 ≤ (x - y)^2 := by
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  rw [abs_le]
  cases le_total M y with
  | inl h => rw [min_eq_left h, max_eq_right (by linarith)]; exact ⟨⟨by linarith, le_rfl⟩, by nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hr)]⟩
  | inr h =>
    rw [min_eq_right h]
    cases le_total (-M) y with
    | inl l => rw [max_eq_right l]; simp [h, l]
    | inr l => rw [max_eq_left l]; exact ⟨⟨le_rfl, by linarith⟩, by nlinarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr hl)]⟩

private lemma row_error {M r : ℝ} (hM : 0 ≤ M) (hr : 0 ≤ r)
    (x y z w : I → ℝ) (hx : ∀ j, |x j| ≤ M) (hy : ∀ j, |y j| ≤ M)
    (hz : (𝔼 j, z j ^ 2) ≤ 1) (ho : (𝔼 j, y j * z j) = 0)
    (hw : ∀ j, |z j - w j| ≤ r * (1 + z j ^ 2)) :
    |(𝔼 j, x j * z j) - (𝔼 j, (x j - y j) * w j)| ≤ 4 * M * r := by
  rw [← sub_zero (𝔼 j, x j * z j), ← ho, ← expect_sub_distrib, ← expect_sub_distrib]
  refine (abs_expect_le _ _).trans ((avg_mono (g := fun j => 2 * M * (r * (1 + z j ^ 2))) ?_).trans ?_)
  · intro j
    rw [show x j * z j - y j * z j - (x j - y j) * w j =
      (x j - y j) * (z j - w j) by ring, abs_mul]
    apply mul_le_mul _ (hw j) (abs_nonneg _) (by positivity)
    linarith [abs_sub (x j) (y j), hx j, hy j]
  · rw [← mul_expect, ← mul_expect, expect_add_distrib, Fintype.expect_const]
    nlinarith [mul_le_mul_of_nonneg_left hz (mul_nonneg hM hr)]

private lemma test_error {M r : ℝ} (hM : 0 ≤ M) (hr : 0 ≤ r)
    (B D : I → I → ℝ) (z w : I → I → ℝ) (u : I → ℝ)
    (hB : ∀ i j, |B i j| ≤ M) (hD : ∀ i j, |D i j| ≤ M)
    (hz : ∀ i, (𝔼 j, z i j ^ 2) ≤ 1) (ho : ∀ i, (𝔼 j, D i j * z i j) = 0)
    (hw : ∀ i j, |z i j - w i j| ≤ r * (1 + z i j ^ 2)) (hu : (𝔼 i, u i ^ 2) ≤ 1) :
    (𝔼 i, u i * (𝔼 j, B i j * z i j)) -
    (𝔼 i, u i * (𝔼 j, (B i j - D i j) * w i j)) ≤ 4 * M * r := by
  rw [← expect_sub_distrib]
  refine (avg_mono (g := fun i => |u i| * (4 * M * r)) ?_).trans ?_
  · intro i
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (row_error hM hr _ _ _ _ (hB i) (hD i) (hz i) (ho i) (hw i)) (abs_nonneg _)
  · rw [← expect_mul]
    exact mul_le_of_le_one_left (by positivity) (avg_abs_le_one _ hu)

omit [Nonempty I] in
private lemma gain (x w : I → I → ℝ) (u : I → ℝ) (t : ℝ)
    (hw : ∀ i, (𝔼 j, w i j ^ 2) ≤ 1) (hu : (𝔼 i, u i ^ 2) ≤ 1) :
    (𝔼 i, 𝔼 j, (x i j - t * u i * w i j)^2) ≤
    (𝔼 i, 𝔼 j, x i j ^ 2) - 2 * t * (𝔼 i, u i * (𝔼 j, x i j * w i j)) + t^2 := by
  have hrow (i : I) :
      (𝔼 j, (x i j - t * u i * w i j)^2) ≤
      (𝔼 j, x i j ^ 2) - 2 * t * (u i * (𝔼 j, x i j * w i j)) + t^2 * (u i ^ 2) := by
    simp_rw [show ∀ j, (x i j - t * u i * w i j)^2 =
      x i j ^ 2 - 2 * t * (u i * (x i j * w i j)) + t^2 * (u i^2) * (w i j ^ 2)
      from fun j => by ring]
    rw [expect_add_distrib, expect_sub_distrib, ← mul_expect, ← mul_expect, ← mul_expect]
    exact add_le_add_right (mul_le_of_le_one_right (by positivity) (hw i)) _
  refine (avg_mono hrow).trans ?_
  rw [expect_add_distrib, expect_sub_distrib, ← mul_expect, ← mul_expect]
  exact add_le_add_right (mul_le_of_le_one_right (sq_nonneg t) hu) _

private theorem step {M η : ℝ} (hM : 0 < M) (hη : 0 < η)
    (Q : Type) (q : ℝ → Q) (v : Q → ℝ)
    (hv : ∀ x : ℝ, (v (q x))^2 ≤ x^2 ∧ |x - v (q x)| ≤ η / (8*M) * (1 + x^2))
    (B : Bool → I → I → ℝ) (hB : ∀ a i j, |B a i j| ≤ M)
    (L : I → P) (D : Bool → I → P → ℝ) (hD : ∀ a i j, |D a i (L j)| ≤ M)
    (hbad : ¬Regular B L η) :
    ∃ (F : I → P → Q) (D' : Bool → I → P × (P → Q) → ℝ),
      (∀ a i j, |D' a i (L j, F j)| ≤ M) ∧
      energy B (fun i => (L i,F i)) D' + (η/2)^2 ≤ energy B L D := by
  unfold Regular at hbad
  push Not at hbad
  obtain ⟨a,u,z,hu,hz,ho,ht⟩ := hbad
  let F (j : I) (s : P) := q (z s j)
  let Y (b : Bool) (i : I) (s : P × (P → Q)) :=
    D b i s.1 + if b = a then η / 2 * u i * v (s.2 (L i)) else 0
  let D' (b : Bool) (i : I) (s : P × (P → Q)) := max (-M) (min M (Y b i s))
  refine ⟨F, D', fun b i j => (clip _ _ _ (hB b i j)).1, ?_⟩
  have hgain : (𝔼 i, 𝔼 j, (B a i j - Y a i (L j,F j))^2) + (η / 2)^2 ≤
      (𝔼 i, 𝔼 j, (B a i j - D a i (L j))^2) := by
    let w (i j : I) := v (F j (L i))
    have hw i : (𝔼 j, w i j ^ 2) ≤ 1 :=
      (avg_mono (fun j => (hv (z (L i) j)).1)).trans (hz (L i))
    have herr := test_error hM.le (show 0 ≤ η / (8 * M) by positivity)
      (B a) (fun i j => D a i (L j)) (fun i => z (L i)) w u (hB a) (hD a)
      (fun i => hz (L i)) (fun i => ho (L i) (D a i))
      (fun i j => (hv _).2) hu
    rw [show 4 * M * (η / (8 * M)) = η / 2 by field_simp; norm_num] at herr
    have hg := gain (fun i j => B a i j - D a i (L j)) w u (η/2) hw hu
    have hc : η / 2 ≤ (𝔼 i, u i * (𝔼 j, (B a i j - D a i (L j)) * w i j)) := by
      linarith
    simp only [Y, ite_true, ← sub_sub]
    unfold w at hg hc
    linarith [mul_le_mul_of_nonneg_left hc hη.le]
  have hpoint (b : Bool) :
      (𝔼 i, 𝔼 j, (B b i j - D' b i (L j,F j))^2) + (if b = a then (η / 2)^2 else 0) ≤
        (𝔼 i, 𝔼 j, (B b i j - D b i (L j))^2) := by
    have hclip : (𝔼 i, 𝔼 j, (B b i j - D' b i (L j,F j))^2) ≤
        (𝔼 i, 𝔼 j, (B b i j - Y b i (L j,F j))^2) :=
      avg_mono fun i => avg_mono fun j => (clip _ _ _ (hB b i j)).2
    by_cases hb : b = a
    · subst b
      rw [if_pos rfl]
      exact (add_le_add_left hclip _).trans hgain
    · simpa [Y, hb] using hclip
  have hsum := sum_le_sum (s := univ) (fun b _ => hpoint b)
  simpa only [sum_add_distrib, Fintype.sum_ite_eq', energy] using hsum

private theorem iteration {M η : ℝ} (hM : 0 < M) (hη : 0 < η)
    (k N : ℕ) :
    ∃ N' : ℕ, ∀ {I P : Type} [Fintype I] [Nonempty I] [Fintype P],
      Fintype.card P ≤ N → ∀ (B : Bool → I → I → ℝ), (∀ a i j, |B a i j| ≤ M) →
      ∀ (L : I → P) (D : Bool → I → P → ℝ), (∀ a i j, |D a i (L j)| ≤ M) →
      energy B L D < k * (η/2)^2 →
      ∃ (R : Type) (_ : Fintype R) (L' : I → R) (g : R → P),
        Fintype.card R ≤ N' ∧ (∀ i, g (L' i) = L i) ∧ Regular B L' η := by
  induction k generalizing N with
  | zero =>
    refine ⟨0, ?_⟩
    intro I P _ _ _ _ B _ L D _ he
    have hge : 0 ≤ energy B L D :=
      sum_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _
    simp at he
    exact False.elim (not_lt.mpr hge he)
  | succ k ih =>
    obtain ⟨Q,ft,q,v,hv⟩ := discretize (η / (8*M)) (by positivity)
    obtain ⟨N',hind⟩ := ih (N * (Fintype.card Q)^N)
    have hq : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨q 0⟩
    refine ⟨max N N', ?_⟩
    intro I P _ _ _ hP B hB L D hD he
    by_cases hr : Regular B L η
    · exact ⟨P,inferInstance,L,id,hP.trans (le_max_left _ _),fun _ => rfl,hr⟩
    obtain ⟨F,D',hd',hdec⟩ := step hM hη Q q v hv B hB L D hD hr
    have hp : Fintype.card (P × (P → Q)) ≤ N * (Fintype.card Q)^N := by
      rw [Fintype.card_prod, Fintype.card_fun]
      gcongr
    rw [Nat.cast_succ] at he
    obtain ⟨R,ftR,L',g,hR,hg,hr⟩ :=
      hind hp B hB (fun i => (L i,F i)) D' hd' (by linarith)
    exact ⟨R,ftR,L',fun s => (g s).1,hR.trans (le_max_right _ _),fun i => congrArg Prod.fst (hg i),hr⟩

/-- The bound on the number of cells is independent of the order
of the input arrays. An initial two-part partition may be prescribed. -/
theorem partition {M η : ℝ} (hM : 0 < M) (hη : 0 < η) :
    ∃ N : ℕ, ∀ {I : Type} [Fintype I] [Nonempty I],
      ∀ (B : Bool → I → I → ℝ), (∀ a i j, |B a i j| ≤ M) →
      ∀ f : I → Bool, ∃ (P : Type) (_ : Fintype P) (L : I → P) (g : P → Bool),
        Fintype.card P ≤ N ∧ (∀ i, g (L i) = f i) ∧ Regular B L η := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2 * M^2 / (η/2)^2)
  obtain ⟨N,hN⟩ := iteration hM hη k 2
  refine ⟨N, ?_⟩
  intro I _ _ B hB f
  refine hN (P := Bool) (by simp) B hB f (fun _ _ _ => 0) (by simpa using hM.le) ?_
  apply lt_of_le_of_lt _ ((div_lt_iff₀ (by positivity : 0 < (η/2)^2)).mp hk)
  have hsum (a : Bool) : (𝔼 i, 𝔼 j, B a i j ^ 2) ≤ M^2 :=
    avg_bound fun i => avg_bound fun j => sq_le_sq.mpr ((hB a i j).trans (le_abs_self _))
  simpa [energy] using sum_le_sum (s := univ) (fun a _ => hsum a)

end Energy
end SC.Fixed
