import SphericalCodes.Reciprocal.Design
import SphericalCodes.Reciprocal.Incidence

/-! # Projective nonincidence over the field of four elements -/
noncomputable section
namespace SC.Reciprocal
open Matrix SC.Constructions EndStatement
open scoped Classical LinearAlgebra.Projectivization

abbrev Point (F : Type) [Field F] (a : ℕ) := ℙ F (Fin (a+1) → F)

def coordinate (F : Type) [Field F] (a : ℕ) :
    (Fin (a+1) → F) →ₗ[F] (Fin (a+1) → F) →ₗ[F] F :=
  LinearMap.mk₂ _ (fun x y => x ⬝ᵥ y)
    add_dotProduct smul_dotProduct dotProduct_add dotProduct_smul

lemma coordinate_form (F : Type) [Field F] (a : ℕ) : Form (coordinate F a) := by
  constructor
  · intro x y h
    funext i
    have he := DFunLike.congr_fun h (Pi.single i 1)
    simpa only [coordinate,LinearMap.mk₂_apply,dotProduct_single_one] using he
  · intro x y
    simp only [coordinate,LinearMap.mk₂_apply,dotProduct_comm x y]

variable {F : Type} [Field F] [Fintype F] {a : ℕ} [Fintype (Point F a)]

lemma point_count (hq : Fintype.card F = 4) :
    Fintype.card (Point F a) * 3 + 1 = 4^(a+1) := by
  have h := Projectivization.card' F (Fin (a+1) → F)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,hq,
    show 4-1 = (3:ℕ) by decide] using h.symm

lemma projective_degree (hq : Fintype.card F = 4) (i : Point F a) :
    ∑ j, support (coordinate F a) i j = (4:ℝ)^a := by
  have h := (coordinate_form F a).row i
  rw [Fintype.card_fun,Fintype.card_fin,hq,pow_succ] at h
  push_cast at h
  linarith only [h]

lemma projective_common (hq : Fintype.card F = 4) (i j : Point F a) (hij : i ≠ j) :
    (support (coordinate F a) * support (coordinate F a)) i j = 3*(4:ℝ)^a/4 := by
  have h := (coordinate_form F a).off i j hij
  rw [hq,projective_degree hq] at h
  push_cast at h
  linarith only [h]

lemma projective_design (hq : Fintype.card F = 4) (ha : 1 ≤ a) :
    Design (support (coordinate F a)) ((4:ℝ)^a) := by
  refine ⟨(coordinate_form F a).symm,support_entries,?_,?_,projective_degree hq,?_⟩
  · have h : (Fintype.card (Point F a):ℝ) * 3 + 1 = 4^(a+1) := by
      exact_mod_cast point_count (a := a) hq
    rw [pow_succ] at h
    linarith only [h]
  · simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) ha
  · ext i j
    rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,
      Matrix.one_apply,ones_apply]
    by_cases hij : i = j
    · subst j; rw [if_pos rfl,(coordinate_form F a).diagonal,projective_degree hq]; ring
    · rw [if_neg hij,projective_common hq i j hij]; ring

/-- The order is twice the number of projective points. The two
different positive weights of the second matrix occur in distinct blocks. -/
theorem projective (hq : Fintype.card F = 4) (ha : 1 ≤ a) :
    let B := support (coordinate F a)
    StochasticPair (red B ((4:ℝ)^a)) (blue B ((4:ℝ)^a)) :=
  (projective_design hq ha).pair

lemma nonuniform (hq : Fintype.card F = 4) (ha : 1 ≤ a) :
    let D := blue (support (coordinate F a)) ((4:ℝ)^a)
    ∃ i j k, 0 < D i j ∧ D i j < D i k := by
  have p := projective_design hq ha
  have hsize : (4:ℝ)^a < Fintype.card (Point F a) := by linarith only [p.size,p.large]
  have hm : 1 < Fintype.card (Point F a) := by
    exact_mod_cast (show (1:ℝ) < Fintype.card (Point F a) by linarith only [hsize,p.large])
  have : Nontrivial (Point F a) := Fintype.one_lt_card_iff_nontrivial.mp hm
  obtain ⟨i,j,hij⟩ := exists_pair_ne (Point F a)
  have hv : ∃ k, support (coordinate F a) i k = 0 := by
    by_contra! h
    have hr (k : Point F a) := (p.entries i k).resolve_left (h k)
    have he := p.row i
    simp only [hr,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at he
    exact hsize.ne he.symm
  obtain ⟨k,hk⟩ := hv
  have hl : 0 < (4:ℝ)^a - 1 := by linarith only [p.large]
  refine ⟨.inl i,.inl j,.inr k,?_⟩
  simp only [blue,Matrix.smul_apply,smul_eq_mul,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
    Matrix.sub_apply,ones_apply,hk,Matrix.one_apply,if_neg hij,sub_zero,mul_one]
  exact ⟨by positivity,by linarith only [inv_pos.mpr hl]⟩

theorem order_42 : Feasible 41 84 (1/43) := by
  obtain ⟨hF⟩ := Fintype.nonempty_field_iff.mpr
    (show IsPrimePow (Fintype.card (Fin 4)) by
      rw [Fintype.card_fin]; exact Nat.prime_two.isPrimePow.pow (by decide : 2 ≠ 0))
  let : Fintype (Point (Fin 4) 2) := Fintype.ofFinite _
  have hq : Fintype.card (Fin 4) = 4 := Fintype.card_fin _
  have hv : Fintype.card (Point (Fin 4) 2) = 21 := by
    have h := point_count (a := 2) hq
    omega
  have hc : Fintype.card (Point (Fin 4) 2 ⊕ Point (Fin 4) 2) = 41+1 := by
    rw [Fintype.card_sum,hv]
  have hp := pair_feasible hc (projective hq (by decide : 1 ≤ 2))
  norm_num at hp
  exact hp

theorem outside_prime_powers {q : ℕ} (hp : IsPrimePow q) (hq : q % 4 = 1) : ¬ q ∣ 42 := by
  intro hd
  have hv := Nat.le_of_dvd (by decide : 0 < 42) hd
  have he : q = 21 := by
    have hg := hp.ne_one
    interval_cases q <;> omega
  subst q
  obtain ⟨p,k,hp,hk⟩ := (isPrimePow_iff_pow_succ _).mp hp
  have h₃ := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ p^(k+1) by rw [hk]; decide)
  have h₇ := (by norm_num : Nat.Prime 7).dvd_of_dvd_pow (show 7 ∣ p^(k+1) by rw [hk]; decide)
  have h₁ := ((Nat.prime_iff.mpr hp).eq_one_or_self_of_dvd 3 h₃)
  have h₂ := ((Nat.prime_iff.mpr hp).eq_one_or_self_of_dvd 7 h₇)
  omega

end SC.Reciprocal
