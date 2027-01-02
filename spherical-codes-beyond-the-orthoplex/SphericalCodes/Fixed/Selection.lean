import SphericalCodes.Fixed.Weights

/-!
# Selecting the cells

Keep labels with controlled weights and diagonals for the partition
argument. The exceptional labels will be included in the subspace
projected away. Their number is small by the two sum estimates.
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators Classical
open Finset SC.Fixed.Energy
namespace SC.Fixed.Approx

variable {h : ℕ} {c C ε : ℝ} (A : Approx h c C ε)

private def normal (τ K : ℝ) (i : A.J) : Bool :=
  decide (A.t i ≤ 1 + τ ∧ (A.m : ℝ) * A.e i ≤ K)

private def cut (τ K : ℝ) (a : Bool) (i j : A.J) :=
  if A.normal τ K i ∧ A.normal τ K j then A.B a true i j else 0

private lemma normal_def {τ K : ℝ} {i : A.J} :
    A.normal τ K i ↔ A.t i ≤ 1 + τ ∧ (A.m : ℝ) * A.e i ≤ K := by simp [normal]

private lemma normal_count {τ K : ℝ} (hτ : 0 < τ) (hK : 0 < K) :
    (𝔼 i, if A.normal τ K i then 0 else (1:ℝ)) ≤ ε / τ^2 + C / K := by
  have hpoint (i : A.J) : (if A.normal τ K i then 0 else (1:ℝ)) ≤
      (A.t i - 1)^2 / τ^2 + (A.m : ℝ) * A.e i / K := by
    have he := A.enonneg i
    split
    · positivity
    · rename_i hn
      rw [normal_def, not_and_or] at hn
      rcases hn with hw|hd
      · apply le_add_of_le_of_nonneg _ (by positivity)
        rw [le_div_iff₀ (by positivity : 0 < τ^2)]
        nlinarith
      · apply le_add_of_nonneg_of_le (by positivity)
        rw [le_div_iff₀ hK]
        linarith
  refine (avg_mono hpoint).trans ?_
  rw [expect_add_distrib, ← expect_div, ← expect_div, ← mul_expect]
  have he : A.m * (𝔼 i, A.e i) ≤ C := by
    simpa [J] using (Fintype.card_mul_expect A.e).le.trans A.etotal
  exact add_le_add (div_le_div_of_nonneg_right A.avg_weight (by positivity))
    (div_le_div_of_nonneg_right he hK.le)

private lemma cut_bound {τ M : ℝ} (hc : 0 ≤ c) (ht : τ ≤ 1) (hM : 0 < M)
    (a : Bool) (i j : A.J) : |A.cut τ M a i j| ≤ 9 * (4 * c + M) := by
  have hR (x y : A.J) (hx : A.normal τ M x) (hy : A.normal τ M y) :
      A.R x y ≤ 4 * c + M := by
    obtain ⟨hx,hd⟩ := (A.normal_def).mp hx
    obtain ⟨hy,_⟩ := (A.normal_def).mp hy
    have h1 : c * A.t x * A.t y ≤ c * 2 * 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hc) (by linarith)
        (zero_le_one.trans (A.tge _)) (by positivity)
    unfold R delta
    split <;> linarith
  unfold cut
  split
  · rename_i hs
    have hsub := real_inner_self_nonneg (x := A.U i + A.U j)
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm (A.U i) (A.U j)] at hsub
    have hK : 0 ≤ A.K i i + 2 * A.K i j + A.K j j := by
      unfold K gram
      nlinarith [mul_nonneg A.mpos_real.le hsub]
    refine (A.B_abs hc a true i j).trans ?_
    linarith [A.K_le hc i i, A.K_le hc j j,
      hR i i hs.1 hs.1, hR i j hs.1 hs.2, hR j j hs.2 hs.2]
  · rw [abs_zero]; positivity

/-- The abstract output of selection. The tests involving signs need
only the plus columns on the right. -/
structure Selection (τ u : ℝ) where
  P : Type
  [ft : Fintype P]
  L : A.J → P
  S : Finset P
  pos : ∀ s ∈ S, 0 < mass L s
  sparse : (𝔼 i, if L i ∈ S then 0 else (1 : ℝ)) ≤ (u / 2)^2
  weights : ∀ s ∈ S, A.weight (coeff L s) ≤ 1 + τ
  diag : ∀ s ∈ S, A.diagCost (coeff L s) ≤ τ^2
  lower : ∀ z : A.J → ℝ, (𝔼 i, z i ^ 2) ≤ 1 → Vanishes L z →
    (∀ i, L i ∉ S → z i = 0) → -τ ≤ form (A.B true true) z z
  small : ∀ s ∈ S, ∀ (a : Bool) (z : A.J → ℝ), (𝔼 i, z i ^ 2) ≤ 1 →
    Vanishes L z → (∀ i, L i ∉ S → z i = 0) → form (A.B a true) (coeff L s) z ≤ τ

attribute [instance] Selection.ft

private lemma cell_weight {P : Type} (L : A.J → P) (s : P) {τ : ℝ} (hs : 0 < mass L s)
    (ht : ∀ i, L i = s → A.t i ≤ 1 + τ) :
    A.weight (coeff L s) ≤ 1 + τ := by
  unfold weight
  have he : (𝔼 i, coeff L s i * (1 + τ)) = 1 + τ := by
    rw [← expect_mul, coeff_sum L s hs, one_mul]
  refine le_trans (avg_mono fun i => ?_) he.le
  by_cases h : L i = s
  · exact mul_le_mul_of_nonneg_left (ht i h) (coeff_nonneg _ _ _)
  · simp [coeff,ind,h]

private lemma cell_diag {P : Type} (L : A.J → P) (s : P) {τ : ℝ} (hs : 0 < mass L s)
    (he : ε ≤ τ^2 * mass L s) :
    A.diagCost (coeff L s) ≤ τ^2 := by
  have h := coeff_product L s s hs
  rw [if_pos rfl] at h
  refine (avg_mono (g := fun i => ε * (coeff L s i)^2)
    (fun i => mul_le_mul_of_nonneg_right (A.emax _) (sq_nonneg _))).trans ?_
  simp only [← mul_expect, sq, h, ← div_eq_mul_inv]
  exact (div_le_iff₀ hs).mpr (by simpa [sq] using he)

private lemma selection_of_regular {P : Type} [Fintype P] {τ M γ η u : ℝ}
    (L : A.J → P) (g : P → Bool) (hg : ∀ i, g (L i) = A.normal τ M i)
    (hr : Regular (A.cut τ M) L η) (he : ε ≤ τ^2 * γ)
    (hγ : 0 < γ) (hη : η ≤ τ)
    (hd : (𝔼 i, if L i ∈ cells L (A.cut τ M) g τ γ then 0 else (1:ℝ)) ≤ (u/2)^2) :
    Nonempty (A.Selection τ u) := by
  let S := cells L (A.cut τ M) g τ γ
  have hp (s : P) (hs : s ∈ S) := (mem_cells _ _).mp hs
  have hm (s : P) (hs : s ∈ S) : 0 < mass L s := hγ.trans_le (hp s hs).2.1
  have hn (i : A.J) (hi : L i ∈ S) : A.normal τ M i := (hg i).symm.trans (hp _ hi).1
  have hcut (a : Bool) (i : A.J) (hi : L i ∈ S)
      (z : A.J → ℝ) (hz : ∀ j, L j ∉ S → z j = 0) :
      (𝔼 j, A.cut τ M a i j * z j) = 𝔼 j, A.B a true i j * z j := by
    refine expect_congr rfl fun j _ => ?_
    by_cases hj : L j ∈ S
    · simp [cut, hn i hi, hn j hj]
    · simp [hz j hj]
  refine ⟨⟨P,L,S,hm,hd,?_,?_,?_,?_⟩⟩
  · intro s hs
    apply A.cell_weight L s (hm s hs)
    intro i hi
    exact ((A.normal_def).mp (hn i (hi ▸ hs : L i ∈ S))).1
  · intro s hs
    exact A.cell_diag L s (hm s hs) (he.trans
      (mul_le_mul_of_nonneg_left (hp s hs).2.1 (sq_nonneg _)))
  · intro z hz hv hs
    have hh := hr true (-z) (fun _ => z) (by simpa) (fun _ => hz) (fun _ => hv)
    have heq : (𝔼 i, (-z) i * (𝔼 j, A.cut τ M true i j * z j)) =
        -form (A.B true true) z z := by
      unfold form
      rw [← expect_neg_distrib]
      refine expect_congr rfl fun i _ => ?_
      by_cases hi : L i ∈ S
      · simp [hcut true i hi z hs]
      · simp [hs i hi]
    exact neg_le.mp ((heq.ge.trans hh).trans hη)
  · intro s hs a z hz hv hz'
    have h := (hp s hs).2.2 a z hz hv
    rw [form, coeff_row, div_le_iff₀ (hm s hs), mul_comm]
    refine le_trans (le_of_eq ?_) h
    refine expect_congr rfl fun i _ => ?_
    by_cases hi : L i = s
    · simp only [hcut a i (hi ▸ hs : L i ∈ S) z hz']
    · simp [ind, hi]

/-- Choose the diagonal accuracy after bounding the number of cells. -/
theorem selection_exists (h : ℕ) {τ u : ℝ} (hc : 0 ≤ c) (C : ℝ)
    (ht : 0 < τ) (ht' : τ ≤ 1) (hu : 0 < u) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ (u/2)^2 ∧
      ∀ A : Approx h c C ε, Nonempty (A.Selection τ u) := by
  let δ := (u/2)^2 / 4
  have hd : 0 < δ := by unfold δ; positivity
  let M := max 1 (C / δ)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCM : C / M ≤ δ := by
    rw [div_le_iff₀ hM, mul_comm, ← div_le_iff₀ hd]
    exact le_max_right _ _
  let η := min τ (δ * τ / 2)
  have hη : 0 < η := by unfold η; positivity
  have hη' : 2 * (η / τ) ≤ δ := by
    rw [← mul_div_assoc, div_le_iff₀ ht]
    linarith [show η ≤ δ * τ / 2 from min_le_right _ _]
  obtain ⟨N,hN⟩ := partition (show 0 < 9 * (4*c+M) by positivity) hη
  let γ := δ / (N+1)
  have hγ : 0 < γ := by unfold γ; positivity
  have hγ' : N * γ ≤ δ :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hγ.le).trans
      (le_of_eq (by unfold γ; field_simp))
  let e := min (min 1 ((u/2)^2)) (min (τ^2 * γ) (δ * τ^2))
  refine ⟨e, by unfold e; positivity, (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _), ?_⟩
  intro A
  obtain ⟨P,ft,L,g,hP,hg,hr⟩ :=
    hN (A.cut τ M) (A.cut_bound hc ht' hM) (A.normal τ M)
  apply A.selection_of_regular L g hg hr
    ((min_le_right _ _).trans (min_le_left _ _)) hγ (min_le_left _ _)
  refine (hr.discard g ht hγ.le).trans ?_
  simp_rw [hg]
  have he : e / τ^2 ≤ δ := (div_le_iff₀ (by positivity : 0 < τ^2)).mpr
    ((min_le_right _ _).trans (min_le_right _ _))
  have hp := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hP) hγ.le
  linarith [A.normal_count ht hM, show 4 * δ = (u/2)^2 by unfold δ; ring]

end SC.Fixed.Approx
