import SphericalCodes.Capacity.Basic

/-! # One extra point at the second jump

Use the negative coordinate vectors, one vector pointing along the
all-ones axis, and a shifted copy of the positive coordinate vectors.
Only a lower bound on their norms is needed before normalization.
-/

noncomputable section
namespace SC.Capacity
open EndStatement
open scoped RealInnerProductSpace

theorem one_extra_smaller {d : ℕ} (hd : 16 ≤ d) :
    Feasible d (2*d+1) (1/((d:ℝ)+3)) := by
  let s := 1 / ((d:ℝ)+3)
  have hd' : (16:ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 < s := by unfold s; positivity
  have hsd : d*s = 1-3*s := by unfold s; field_simp; ring
  let e (i : Fin d) : Space d := EuclideanSpace.single i 1
  let z : Space d := WithLp.toLp 2 (fun _ => 1)
  let a := (1/4 : ℝ) • z
  let v (i : Fin d) := (1+s) • e i - s • z
  let w (i : Fin d) := -e i
  have he (i j : Fin d) : ⟪e i,e j⟫ = if i=j then 1 else 0 := by
    simp [e, EuclideanSpace.inner_single_left]
  have hz (i : Fin d) : ⟪e i,z⟫ = 1 := by simp [e, z, EuclideanSpace.inner_single_left]
  have hz' (i : Fin d) : ⟪z,e i⟫ = 1 := by rw [real_inner_comm, hz]
  have hzz : ⟪z,z⟫ = d := by rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [z, dotProduct]
  have hv (i j : Fin d) : ⟪v i,v j⟫ =
      (1+s)^2 * (if i=j then 1 else 0) - 2*s*(1+s) + d*s^2 := by
    simp only [v, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hz, hz', he, hzz]
    ring
  have hvw (i j : Fin d) : ⟪v i,w j⟫ ≤ s := by
    simp only [v, w, inner_neg_right, inner_sub_left, real_inner_smul_left, hz', he]
    split <;> linarith
  have hva (i : Fin d) : ⟪v i,a⟫ ≤ s := by
    simp only [v, a, real_inner_smul_right, inner_sub_left, real_inner_smul_left, hz, hzz]
    linarith
  have hwa (i : Fin d) : ⟪w i,a⟫ ≤ s := by
    simp only [w, a, real_inner_smul_right, inner_neg_left, hz]
    linarith
  refine SC.Affine.realize (Sum.elim (Sum.elim v w) (fun _ : Unit => a))
    finrank_euclideanSpace_fin ?_ hs.le ?_ ?_
  · simp [two_mul]
  · rintro ((i|i)|_)
    · rw [Sum.elim_inl, Sum.elim_inl, hv, if_pos rfl]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sq_nonneg s)]
    · simp only [Sum.elim_inl, Sum.elim_inr, w, inner_neg_left, inner_neg_right, neg_neg, he, if_true, le_refl]
    · simp only [Sum.elim_inr, a, real_inner_smul_left, real_inner_smul_right, hzz]
      linarith
  · rintro ((i|i)|_) ((j|j)|_) hij <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · rw [hv, if_neg (by simpa using hij)]
      nlinarith [congrArg (· * s) hsd]
    · exact hvw i j
    · exact hva i
    · rw [real_inner_comm]; exact hvw j i
    · simp only [w, inner_neg_left, inner_neg_right, neg_neg, he, if_neg (by simpa using hij : i ≠ j)]
      exact hs.le
    · exact hwa i
    · rw [real_inner_comm]; exact hva j
    · rw [real_inner_comm]; exact hwa j
    · simp at hij

theorem one_extra_strict {d : ℕ} (hd : 16 ≤ d) :
    ρ d (2*d+1) < 1/((d:ℝ)+2) := by
  refine (SC.rho_le (by omega : 2 ≤ 2*d+1) (one_extra_smaller hd)).trans_lt ?_
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

theorem one_extra {d : ℕ} (hd : 16 ≤ d) :
    Feasible d (2*d+1) (1/((d:ℝ)+2)) := by
  obtain ⟨x,hx⟩ := one_extra_smaller hd
  exact ⟨x,code_mono hx (one_div_le_one_div_of_le (by positivity) (by linarith))⟩

end SC.Capacity
