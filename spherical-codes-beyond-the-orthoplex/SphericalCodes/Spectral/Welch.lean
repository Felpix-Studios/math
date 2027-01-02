import SphericalCodes.Spectral.Spectrum
import SphericalCodes.Core.Minimum
import SphericalCodes.Fixed.Setup

/-! # Welch's bound for opposite pairs with at most one endpoint removed -/

noncomputable section
namespace SC.Spectral
open EndStatement Matrix Finset SC.Fixed
open scoped RealInnerProductSpace

variable {d h : ℕ} {s : ℝ}

theorem trace_sq_rank {ι : Type} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℝ} (hG : G.IsHermitian) :
    G.trace ^ 2 ≤ G.rank * frobSq G := by
  let e := hG.eigenvalues
  let S : Finset ι := {i | e i ≠ 0}
  have h : ∑ i ∈ S, e i = ∑ i, e i := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    by_contra h
    exact hi (mem_filter.mpr ⟨mem_univ i,h⟩)
  have hcs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) e
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,h] at hcs
  rw [trace_eig hG, hG.rank_eq_card_non_zero_eigs,Fintype.card_subtype,← trace_mul_self hG,
    trace_sq hG]
  exact hcs.trans (mul_le_mul_of_nonneg_left
    (sum_le_univ_sum_of_nonneg (f := fun i => e i ^ 2) (fun _ => sq_nonneg _))
    (Nat.cast_nonneg _))

/-- The finite bound for a set of `d+h` unit representatives. -/
theorem welch (hd : 0 < d) (hh : 0 < h) (u : Fin (d+h) → Space d)
    (hu : ∀ i, ⟪u i,u i⟫ = 1)
    (ha : ∀ i j, i ≠ j → |⟪u i,u j⟫| ≤ s) :
    Real.sqrt ((h:ℝ) / (d*((d:ℝ)+h-1))) ≤ s := by
  have hi : 1 < d+h := by omega
  have hs : 0 ≤ s := (abs_nonneg _).trans
    (ha ⟨0,by omega⟩ ⟨1,hi⟩ (by simp))
  let G := gram ℝ u
  have ht : G.trace = (d:ℝ)+h := by
    rw [trace_sum]
    simp only [G,gram_apply,hu]
    simp
  have hb : frobSq G ≤ ((d:ℝ)+h) * (1 + (d+h-1:ℝ)*s^2) := by
    have hb' (i j : Fin (d+h)) : G i j ^ 2 ≤ s^2 + if i=j then 1-s^2 else 0 := by
      by_cases hij : i = j
      · subst j
        rw [show G i i = 1 from hu i,if_pos rfl]
        linarith
      rw [if_neg hij,add_zero]
      exact sq_le_sq.mpr ((ha i j hij).trans (le_abs_self _))
    refine (sum_le_sum fun i _ => sum_le_sum fun j _ => hb' i j).trans ?_
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
      Fintype.sum_ite_eq,Nat.cast_add]
    exact le_of_eq (by ring)
  have h0 := (trace_sq_rank (isHermitian_gram ℝ u)).trans
    (mul_le_mul (Nat.cast_le.mpr (SC.gram_rank_le u)) hb (frobSq_nn _) (Nat.cast_nonneg _))
  change G.trace ^ 2 ≤ _ at h0
  rw [ht] at h0
  have hp : (1:ℝ) < d+h := by exact_mod_cast hi
  rw [Real.sqrt_le_iff,div_le_iff₀ (mul_pos (by positivity) (sub_pos.mpr hp))]
  refine ⟨hs,le_of_mul_le_mul_left ?_ (by linarith : (0:ℝ) < d+h)⟩
  linarith only [h0]

/-- With at most one missing endpoint, either representative of every
distinct pair still has an opposite endpoint available. -/
theorem welch_antipodal (hd : 0 < d) (hh : 0 < h) (u : Fin (d+h) → Space d)
    (S : Set (Fin (d+h) × Bool)) (hS : Sᶜ.Subsingleton)
    (hc : Code (fun i : S => sign i.val.2 • u i.val.1) s) :
    Real.sqrt ((h:ℝ) / (d*((d:ℝ)+h-1))) ≤ s := by
  have hhas (i : Fin (d+h)) : ∃ a : Bool, (i,a) ∈ S := by
    by_contra! h
    exact (show true ≠ false by decide) (congrArg Prod.snd (hS (h true) (h false)))
  choose a ha using hhas
  apply welch hd hh u
  · intro i
    have h := hc.1 ⟨(i,a i),ha i⟩
    simp only [real_inner_smul_left,real_inner_smul_right,← mul_assoc,sign_sq,one_mul] at h
    exact h
  intro i j hij
  have hprod (b b' : Bool) (hi : (i,b) ∈ S) (hj : (j,b') ∈ S) :
      (sign b * sign b') * ⟪u i,u j⟫ ≤ s := by
    have h := hc.2 ⟨(i,b),hi⟩ ⟨(j,b'),hj⟩ (fun e => hij (congrArg (fun x : S => x.val.1) e))
    simpa only [real_inner_smul_left, real_inner_smul_right,mul_assoc,mul_left_comm] using h
  have hop : (i,!(a i)) ∈ S ∨ (j,!(a j)) ∈ S := by
    by_contra! h
    exact hij (congrArg Prod.fst (hS h.1 h.2))
  have h₁ := hprod _ _ (ha i) (ha j)
  have hneg (b : Bool) : sign (!b) = -sign b := by cases b <;> norm_num [sign]
  have h₂ : -((sign (a i) * sign (a j)) * ⟪u i,u j⟫) ≤ s := by
    rcases hop with hi|hj
    · simpa only [hneg,neg_mul] using hprod _ _ hi (ha j)
    simpa only [hneg,mul_neg,neg_mul] using hprod _ _ (ha i) hj
  have hsign (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]
  have h := abs_le.mpr ⟨neg_le.mp h₂,h₁⟩
  simpa only [abs_mul,hsign,one_mul] using h

end SC.Spectral
