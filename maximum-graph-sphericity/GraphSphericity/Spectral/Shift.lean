import GraphSphericity.Odd.Defs

/-! # The shifted Gram matrix and its quadratic form -/

noncomputable section
namespace GS.Spectral
open EndStatement GS.Odd Matrix Finset
open scoped RealInnerProductSpace

variable {ι : Type} [DecidableEq ι] {d : ℕ} {s : ℝ} {x : ι → Space d}

theorem shift_symm (s : ℝ) (x : ι → Space d) : (shift s x).IsSymm := by
  ext i j
  simp only [transpose_apply,shift,of_apply,real_inner_comm (x i) (x j),eq_comm (a := j)]

theorem shift_h (s : ℝ) (x : ι → Space d) : (shift s x).IsHermitian :=
  isHermitian_iff_isSymm.mpr (shift_symm s x)

theorem shift_diag (s : ℝ) (x : ι → Space d) (i : ι) : shift s x i i = 0 := by
  simp [shift]

theorem shift_offdiag (s : ℝ) (x : ι → Space d) {i j : ι} (hij : i ≠ j) :
    shift s x i j = (s-⟪x i,x j⟫)/(1-s) := by
  simp [shift,hij]

theorem shift_nonneg (h : Code x s) (ht : s < 1) (i j : ι) : 0 ≤ shift s x i j := by
  by_cases hij : i = j
  · subst j
    exact (shift_diag s x i).ge
  rw [shift_offdiag s x hij]
  exact div_nonneg (sub_nonneg.mpr (h.2 _ _ hij)) (sub_nonneg.mpr ht.le)

theorem shift_le (h : Code x (ceiling d)) (hd : 1 ≤ d) (i j : ι) :
    shift (ceiling d) x i j ≤ C (param d) := by
  by_cases hij : i = j
  · subst j
    rw [shift_diag,C,param]
    positivity
  have hn (i : ι) : ‖x i‖ = 1 := by
    have hi := h.1 i
    rw [real_inner_self_eq_norm_sq] at hi
    nlinarith [norm_nonneg (x i)]
  have ha := (abs_le.mp (abs_real_inner_le_norm (x i) (x j))).1
  rw [hn,hn] at ha
  have ht := sub_pos.mpr (ceiling_lt hd)
  rw [shift_offdiag _ _ hij,C,← ratio hd,div_le_iff₀ ht,add_mul,mul_assoc,
    div_mul_cancel₀ _ ht.ne']
  linarith

theorem shift_submatrix (s : ℝ) (x : ι → Space d) {κ : Type} [DecidableEq κ]
    (e : κ → ι) (he : Function.Injective e) :
    (shift s x).submatrix e e = shift s (x ∘ e) := by
  ext i j
  simp [shift,he.eq_iff]

theorem shift_eq (h : Code x s) (ht : s < 1) :
    shift s x = 1 + (s/(1-s)) • Matrix.of (fun _ _ => 1) - (1-s)⁻¹ • gram ℝ x := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [shift_diag,Matrix.sub_apply,Matrix.add_apply,one_apply_eq,Matrix.smul_apply,
      smul_eq_mul,gram_apply,h.1,of_apply,mul_one]
    field_simp [(sub_pos.mpr ht).ne']
    ring
  simp [shift_offdiag _ _ hij,one_apply,hij,gram_apply,div_eq_mul_inv]
  ring

variable [Fintype ι]

theorem shift_dot (h : Code x s) (ht : s < 1) (a : ι → ℝ) :
    a ⬝ᵥ (shift s x *ᵥ a) =
      a ⬝ᵥ a + s/(1-s)*(∑ i, a i)^2 - (1-s)⁻¹ * (a ⬝ᵥ (gram ℝ x *ᵥ a)) := by
  have hJ : a ⬝ᵥ (Matrix.of (fun _ _ => 1) *ᵥ a) = (∑ i, a i)^2 := by
    simp [dotProduct,mulVec,sq,sum_mul]
  simp only [shift_eq h ht,sub_mulVec,add_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,
    dotProduct_add,dotProduct_smul,hJ,smul_eq_mul]

theorem shift_upper (h : Code x s) (hs : 0 < s) (ht : s < 1) (a : ι → ℝ) :
    a ⬝ᵥ (shift s x *ᵥ a) ≤ (1 + Fintype.card ι * (s/(1-s))) * (a ⬝ᵥ a) := by
  have hg : 0 ≤ a ⬝ᵥ (gram ℝ x *ᵥ a) := by
    simpa using (posSemidef_gram ℝ x).dotProduct_mulVec_nonneg a
  have hb : (∑ i, a i)^2 ≤ Fintype.card ι * (a ⬝ᵥ a) := by
    simpa [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1 : ℝ)) a
  have hu := sub_pos.mpr ht
  rw [shift_dot h ht]
  linarith only [mul_le_mul_of_nonneg_left hb (div_pos hs hu).le,
    mul_nonneg (inv_nonneg.mpr hu.le) hg]

end GS.Spectral
