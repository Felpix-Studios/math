import SphericalCodes.Reciprocal.Coloring

/-! # Identical columns of stochastic pairs -/
noncomputable section
namespace SC.Reciprocal
open Matrix SC.Constructions EndStatement Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V C D : Matrix ι ι ℝ}

lemma kernel_root (hv : V.IsSymm) {x : ι → ℝ} (hx : H V *ᵥ x = 0) :
    V *ᵥ x = 0 := by
  have h : V *ᵥ (V *ᵥ x) = 0 := by
    rw [mulVec_mulVec,← H_square hv,add_mulVec,add_mulVec,← mulVec_mulVec,hx,
      mulVec_zero,add_zero,add_zero]
  have hh := congrArg (fun y => x ⬝ᵥ y) h
  change x ⬝ᵥ (V *ᵥ (V *ᵥ x)) = x ⬝ᵥ (0:ι → ℝ) at hh
  rw [dotProduct_mulVec, ← hv.eq, vecMul_transpose, hv.eq,dotProduct_zero] at hh
  exact dotProduct_self_eq_zero.mp hh

lemma pair_cap (p : StochasticPair C D) (i j : ι) :
    C i j + D i j ≤ 4/(Fintype.card ι:ℝ) := by
  have h := entry_bound (H_psd (p.hCsym.sub p.hDsym))
    (fun i => ((from_pair p).1.hdiag i).le) i j
  have h1 := congrArg (fun A : Matrix ι ι ℝ => A i j) (dictionary_S p)
  simp only [S_apply,Matrix.add_apply] at h1
  have h2 := (abs_le.mp h).1
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  linarith only [h1,h2]

/-- The classes of identical columns are exactly the pairs of simultaneous zeros. -/
theorem twins (p : StochasticPair C D) (i j : ι) :
    (C i j = 0 ∧ D i j = 0) ↔ (∀ k, C k i = C k j ∧ D k i = D k j) := by
  constructor
  · rintro ⟨hc,hd⟩
    let x : ι → ℝ := Pi.single i (1:ℝ) - Pi.single j 1
    have hv := p.hCsym.sub p.hDsym
    have hq : star x ⬝ᵥ (H (C-D) *ᵥ x) = 0 := by
      rw [quadratic_sub _ (H_symm hv),dictionary p]
      simp only [Matrix.add_apply,Matrix.sub_apply,avg_apply,hc,hd,p.hCdiag,p.hDdiag]
      ring
    have hh := ((H_psd hv).dotProduct_mulVec_zero_iff x).mp hq
    have hx := kernel_root hv hh
    rw [dictionary p] at hh
    intro k
    have h1 := congrFun hh k
    have h2 := congrFun hx k
    simp only [x,mulVec_sub,mulVec_single_one,Pi.sub_apply,Matrix.col_apply,
      Matrix.sub_apply,Matrix.add_apply,avg_apply,Pi.zero_apply] at h1 h2
    constructor <;> linarith only [h1,h2]
  · intro h
    exact ⟨(h i).1.symm.trans (p.hCdiag i),(h i).2.symm.trans (p.hDdiag i)⟩

theorem different_classes (p : StochasticPair C D) (i j : ι)
    (h : ¬∀ k, C k i = C k j ∧ D k i = D k j) :
    (0 < C i j ∧ D i j = 0) ∨ (C i j = 0 ∧ 0 < D i j) := by
  have hn := mt (twins p i j).mp h
  rcases mul_eq_zero.mp (pair_disjoint p i j) with hc|hd
  · exact Or.inr ⟨hc,lt_of_le_of_ne (p.hDnonneg i j) (fun h => hn ⟨hc,h.symm⟩)⟩
  · exact Or.inl ⟨lt_of_le_of_ne (p.hCnonneg i j) (fun h => hn ⟨h.symm,hd⟩),hd⟩

/-- Any map that takes equal values on the two ends of every positive
entry, in either matrix, is constant. -/
lemma constant_on_support (p : StochasticPair C D) (f : ι → Bool)
    (hf : ∀ i j, f i ≠ f j → C i j = 0 ∧ D i j = 0) (i j : ι) : f i = f j := by
  by_contra h
  have ht := (twins p i j).mp (hf i j h)
  have hz (k : ι) : C i k = 0 := by
    rw [← p.hCsym.apply i k]
    by_cases hk : f k = f i
    · rw [(ht k).1]; exact (hf k j (hk ▸ h)).1
    · exact (hf k i hk).1
  have := p.hCrow i
  simp [hz] at this

end SC.Reciprocal
