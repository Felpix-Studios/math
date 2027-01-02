import SphericalCodes.Reciprocal.FixedPoint

/-! # The coloring criterion for prescribed supports -/
noncomputable section
namespace SC.Reciprocal
open Matrix SC.Constructions EndStatement Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V E C D : Matrix ι ι ℝ}

def Supports (E C D : Matrix ι ι ℝ) : Prop :=
  (∀ i j, C i j ≠ 0 → E i j = 1) ∧ (∀ i j, D i j ≠ 0 → E i j = -1)

lemma fixed_of_support (p : StochasticPair C D) (hs : Supports E C D) :
    C - D = step E (C - D) := by
  ext i j
  rw [step,Matrix.of_apply,dictionary_S p,Matrix.add_apply,Matrix.sub_apply]
  by_cases hc : C i j = 0
  · by_cases hd : D i j = 0
    · simp [hc,hd]
    · simp [hc,hs.2 i j hd]
  · have hd := (mul_eq_zero.mp (pair_disjoint p i j)).resolve_left hc
    simp [hs.1 i j hc,hd]

namespace Coloring
variable (p : Coloring E)
include p

lemma fixed_diag (h : V = step E V) (i : ι) : V i i = 0 := by
  have ht := congrArg (fun A : Matrix ι ι ℝ => A i i) h
  simpa only [step,Matrix.of_apply,p.diag,zero_mul] using ht

lemma fixed_abs (h : V = step E V) (i j : ι) (hij : i ≠ j) : |V i j| = |S V i j| := by
  have ht := congrArg (fun A : Matrix ι ι ℝ => A i j) h
  change V i j = E i j * S V i j at ht
  rcases p.sign i j hij with he | he <;> rw [ht,abs_mul,he] <;> simp

lemma fixed_square (hv : V.IsSymm) (h : V = step E V) (i : ι) :
    S V i i ^ 2 = 2 * S V i i - 4/(Fintype.card ι:ℝ) * (∑ j, H V i j) := by
  have ht := row_square hv i
  rw [sum_eq_single i] at ht
  · rw [p.fixed_diag h] at ht
    rw [S_apply] at ht ⊢
    simp only [div_eq_mul_inv] at ht ⊢
    linarith only [ht]
  · intro j _ hji
    rw [← sq_abs (V i j),p.fixed_abs h i j (Ne.symm hji),sq_abs,sub_self]
  · simp

lemma fixed_admissible (hm : 2 ≤ Fintype.card ι)
    (hv : V.IsSymm) (h : V = step E V) (hr : ∀ i, ∑ j, V i j = 0) :
    Admissible V (2/(Fintype.card ι:ℝ)) := by
  have hm' : (2:ℝ) ≤ Fintype.card ι := by exact_mod_cast hm
  have h1 : 2/(Fintype.card ι:ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hm'
  have hd (i : ι) : H V i i = 2/(Fintype.card ι:ℝ) := by
    have ht := p.fixed_square hv h i
    rw [H_center hv hr, mul_zero, sub_zero] at ht
    have hle : S V i i ≤ 1 := by
      rw [S_apply]
      exact (sub_le_self _ (H_psd hv).diag_nonneg).trans h1
    have hz : S V i i = 0 := by nlinarith
    rw [S_apply] at hz
    exact (sub_eq_zero.mp hz).symm
  refine ⟨hv,p.fixed_diag h,hr,hd,?_⟩
  intro i j hij
  have hh := entry_bound (H_psd hv) (fun i => (hd i).le) i j
  rw [p.fixed_abs h i j hij,S_apply,abs_of_nonneg (sub_nonneg.mpr (abs_le.mp hh).2)]
  linarith

lemma fixed_support (h : V = step E V) (hp : Admissible V (2/(Fintype.card ι:ℝ))) : Supports E (left V) (right V) := by
  have he (i j : ι) : V i j = E i j * S V i j := congrArg (fun A : Matrix ι ι ℝ => A i j) h
  constructor
  · intro i j hij
    by_cases ht : i = j
    · subst j
      have hx := he i i
      rw [p.diag,zero_mul] at hx
      simp only [left,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,hx] at hij
      have ht : S V i i = 0 := by rw [S_apply,hp.hdiag,sub_self]
      exact False.elim (hij (by simp [ht]))
    rcases p.sign i j ht with hm | hm
    · exact hm
    · exact False.elim (hij (by simp [left,he i j,hm]))
  · intro i j hij
    by_cases ht : i = j
    · subst j
      have hx := he i i
      rw [p.diag,zero_mul] at hx
      simp only [right,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,hx] at hij
      have ht : S V i i = 0 := by rw [S_apply,hp.hdiag,sub_self]
      exact False.elim (hij (by simp [ht]))
    rcases p.sign i j ht with hm | hm
    · exact False.elim (hij (by simp [right,he i j,hm]))
    · exact hm

/-- Proposition 4.3. The unique solution is centered precisely when a pair exists. -/
theorem test (hm : 2 ≤ Fintype.card ι) :
    ∃! V : Matrix ι ι ℝ, V.IsSymm ∧ V = step E V ∧
      ((∀ i, ∑ j, V i j = 0) ↔ ∃ C D, StochasticPair C D ∧ Supports E C D) ∧
      (∀ C D, StochasticPair C D → Supports E C D → C = left V ∧ D = right V) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨V,⟨hv,h⟩,_⟩ := p.fixed
  have hid (C D : Matrix ι ι ℝ) (hcd : StochasticPair C D) (hs : Supports E C D) :
      V = C - D := p.unique hv (hcd.hCsym.sub hcd.hDsym) h (fixed_of_support hcd hs)
  refine ⟨V,⟨hv,h,⟨?_,?_⟩,?_⟩,fun _ hh => p.unique hh.1 hv hh.2.1 h⟩
  · intro hr
    exact ⟨_,_,to_pair (p.fixed_admissible hm hv h hr),p.fixed_support h (p.fixed_admissible hm hv h hr)⟩
  · rintro ⟨C,D,hcd,hs⟩ i
    rw [hid C D hcd hs]
    simp only [Matrix.sub_apply,sum_sub_distrib,hcd.hCrow,hcd.hDrow,sub_self]
  · intro C D hcd hs
    rw [hid C D hcd hs]
    exact ⟨(from_pair hcd).2.1.symm,(from_pair hcd).2.2.symm⟩

end Coloring
end SC.Reciprocal
