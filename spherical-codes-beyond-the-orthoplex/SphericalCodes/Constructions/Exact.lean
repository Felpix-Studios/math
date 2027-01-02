import SphericalCodes.Constructions.Paley
import SphericalCodes.Constructions.Repeat
import SphericalCodes.Core.Minimum

/-!
# Attainment and distinct codes from distinct divisors

The scaled deficit 1 - (d+2)⟪x,y⟫ takes just three values on distinct labels.
They are 0, d+1 and 4q/(q-1). The last value lies in (0,8] and determines q.
-/

noncomputable section
namespace SC.Constructions
open EndStatement Matrix
open scoped RealInnerProductSpace

variable {q t d : ℕ}

def marker (q : ℕ) : ℝ := 4 * q / ((q : ℝ) - 1)

lemma marker_bounds (hq : 1 < q) : 0 < marker q ∧ marker q ≤ 8 := by
  have hp : (2:ℝ) ≤ q := by exact_mod_cast hq
  have ht : 0 < (q : ℝ) - 1 := by linarith
  unfold marker
  rw [div_le_iff₀ ht]
  exact ⟨div_pos (by linarith) ht, by linarith⟩

lemma marker_injective {r : ℕ} (hq : 1 < q) (hr : 1 < r) (h : marker q = marker r) :
    q = r := by
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
  have hr' : 1 < (r : ℝ) := by exact_mod_cast hr
  rw [marker, marker, div_eq_div_iff (by linarith) (by linarith)] at h
  exact_mod_cast (show (q : ℝ) = r by nlinarith)

def deficit {d : ℕ} (x y : Space d) := 1 - ((d : ℝ) + 2) * ⟪x, y⟫

/-- The extra off-diagonal value is attained, and there are no more values. -/
structure Marked (q : ℕ) (X : Fin (2*d+2) → Space d) : Prop where
  code : Code X (1 / ((d : ℝ) + 2))
  occurs : ∃ i j, i ≠ j ∧ deficit (X i) (X j) = marker q
  values : ∀ i j, i ≠ j → deficit (X i) (X j) = 0 ∨
    deficit (X i) (X j) = (d : ℝ) + 1 ∨ deficit (X i) (X j) = marker q

lemma marked_not_congruent {q r : ℕ} {X Y : Fin (2*d+2) → Space d}
    (hd : 8 ≤ d) (hq : 1 < q) (hr : 1 < r) (hne : q ≠ r)
    (hx : Marked q X) (hy : Marked r Y) : ¬ EndStatement.Congruent X Y := by
  rintro ⟨e, he⟩
  obtain ⟨i, j, hij, hv⟩ := hx.occurs
  have hm := marker_bounds hq
  have hd' : (8:ℝ) ≤ d := by exact_mod_cast hd
  have hv' : deficit (Y (e i)) (Y (e j)) = marker q := by
    rw [deficit, ← he]
    exact hv
  have h := hy.values (e i) (e j) (e.injective.ne hij)
  rw [hv'] at h
  rcases h with h | h | h
  · linarith
  · linarith
  · exact hne (marker_injective hq hr h)

section Gram
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {C D : Matrix ι ι ℝ} {X Y : ι → Space d}

lemma same_deficit (hcard : Fintype.card ι = d + 1)
    (h : ∀ i j, ⟪X i, X j⟫ = (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ)+1) *
      ((if i = j then 1 else 0) + 1 / (Fintype.card ι : ℝ) - 2 * C i j))
    {i j : ι} (hij : i ≠ j) :
    deficit (X i) (X j) = 2 * (Fintype.card ι : ℝ) * C i j := by
  rw [deficit, h, if_neg hij, hcard, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

lemma cross_deficit (hcard : Fintype.card ι = d + 1) (g : EqualityGram X Y C D) (i j : ι) :
    deficit (X i) (Y j) = 0 ∨ deficit (X i) (Y j) = (d : ℝ) + 1 := by
  obtain ⟨_, _, hg⟩ := g
  rw [deficit, hg, hcard, Nat.cast_add, Nat.cast_one]
  by_cases hij : i = j
  · right
    rw [if_pos hij]
    field_simp
    ring
  · left
    rw [if_neg hij]
    field_simp
    ring

lemma marked_of_entries (hcard : Fintype.card ι = d + 1)
    (p : StochasticPair C D)
    (hc : ∀ i j, C i j = 0 ∨ 2 * (Fintype.card ι : ℝ) * C i j = marker q)
    (hd : ∀ i j, D i j = 0 ∨ 2 * (Fintype.card ι : ℝ) * D i j = marker q) :
    ∃ X : Fin (2*d+2) → Space d, Marked q X := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by rw [hcard]; omega)
  obtain ⟨X, Y, g, h, _⟩ := pair_realization hcard p
  let e : Fin (2*d+2) ≃ ι ⊕ ι := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum, hcard]; omega)).symm
  refine ⟨(Sum.elim X Y) ∘ e, code_comp h e.injective, ?_, ?_⟩
  · let i := Classical.arbitrary ι
    obtain ⟨j, hj⟩ : ∃ j, C i j ≠ 0 := by
      by_contra! hz
      simpa [hz] using p.hCrow i
    have hij : i ≠ j := fun h ↦ hj (by rw [← h, p.hCdiag])
    refine ⟨e.symm (.inl i), e.symm (.inl j), e.symm.injective.ne (by simpa using hij), ?_⟩
    simp only [Function.comp_apply, Equiv.apply_symm_apply, Sum.elim_inl]
    rw [same_deficit hcard g.1 hij]
    exact (hc i j).resolve_left hj
  · intro i j hij
    have hn := e.injective.ne hij
    simp only [Function.comp_apply]
    generalize e i = a, e j = b at hn ⊢
    rcases a with i | i <;> rcases b with j | j
    · rw [Sum.elim_inl, Sum.elim_inl, same_deficit hcard g.1 (by simpa using hn)]
      rcases hc i j with hz | hz
      · left; rw [hz, mul_zero]
      · exact Or.inr (Or.inr hz)
    · exact (cross_deficit hcard g i j).imp_right Or.inl
    · rw [deficit, real_inner_comm]
      exact (cross_deficit hcard g j i).imp_right Or.inl
    · rw [Sum.elim_inr, Sum.elim_inr, same_deficit hcard g.2.1 (by simpa using hn)]
      rcases hd i j with hz | hz
      · left; rw [hz, mul_zero]
      · exact Or.inr (Or.inr hz)

end Gram

lemma marked_repetition {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (h : Fintype.card F % 4 = 1) (ht : 0 < t) (hm : Fintype.card F * t = d+1) :
    ∃ X : Fin (2*d+2) → Space d, Marked (Fintype.card F) X := by
  have hr := repeated_pair ht (paley_pair h)
  have ha {E : Matrix F F ℝ} (hd : ∀ i, E i i = 0)
      (hs : ∀ i j, i ≠ j → E i j = 1 ∨ E i j = -1) (i j : F × Fin t) :
      repeated t (paley E) i j = 0 ∨
        2 * (Fintype.card (F × Fin t) : ℝ) * repeated t (paley E) i j = marker (Fintype.card F) := by
    rw [repeated_apply]
    rcases paley_entries hd hs i.1 j.1 with he | he
    · left; rw [he, zero_div]
    · right
      rw [he, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, marker]
      have h' : 1 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
      have hn := (sub_pos.mpr h').ne'
      field_simp
      ring
  refine marked_of_entries (by simpa using hm) hr
    (ha char_diag (fun _ _ ↦ char_sign)) (ha (by simp) ?_)
  intro i j hij
  rcases char_sign hij with h | h <;> simp [h]

theorem marked_of_divisor (hq : IsPrimePow q) (hmod : q % 4 = 1) (hdvd : q ∣ d+1) :
    ∃ X : Fin (2*d+2) → Space d, Marked q X := by
  obtain ⟨t, ht⟩ := hdvd
  have hp : 0 < t := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at ht
    omega
  obtain ⟨hF⟩ := Fintype.nonempty_field_iff.mpr (show IsPrimePow (Fintype.card (Fin q)) by simpa)
  simpa only [Fintype.card_fin] using marked_repetition (F := Fin q)
    (by simpa only [Fintype.card_fin] using hmod) hp (by simpa using ht.symm)

theorem exact_orders (lower : TwoExtraLower) : ExactOrders := by
  intro d q hd hq hmod hdvd
  obtain ⟨X, hX⟩ := marked_of_divisor hq hmod hdvd
  exact le_antisymm (rho_le (by omega) ⟨X, hX.code⟩) (lower d hd)

theorem many_of_divisors {N : ℕ} (hd : 8 ≤ d) (q : Fin N → ℕ)
    (hi : Function.Injective q) (hp : ∀ i, IsPrimePow (q i))
    (hm : ∀ i, q i % 4 = 1) (hv : ∀ i, q i ∣ d+1) : Many N d := by
  choose X hX using fun i ↦ marked_of_divisor (hp i) (hm i) (hv i)
  exact ⟨X, fun i ↦ (hX i).code, fun i j hij ↦ marked_not_congruent hd
    (hp i).one_lt (hp j).one_lt (hi.ne hij) (hX i) (hX j)⟩

end SC.Constructions
