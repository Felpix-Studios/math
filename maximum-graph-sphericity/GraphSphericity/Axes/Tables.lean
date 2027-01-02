import GraphSphericity.Axes.Displacements

/-!
# The affine constraint on each two-by-two table

We first choose positive magnitudes with a prescribed signed sum. Then
we solve for the two axis corrections by matching the first column and
row. The affine constraint forces the fourth entry.
-/

noncomputable section
namespace GS.Axes
open Finset

private lemma magnitudes {I : Type} [Fintype I] (σ : I → ℝ) (q : I) (R : ℝ)
    (hσ : ∀ i, σ i ^ 2 = 1) (h : (∀ i, σ i = σ q) → 0 < σ q * R) :
    ∃ t : I → ℝ, (∀ i, 0 < t i) ∧ ∑ i, σ i * t i = R := by
  classical
  by_cases he : ∀ i, σ i = σ q
  · let _ : Nonempty I := ⟨q⟩
    have hp : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    refine ⟨fun _ => σ q * R / Fintype.card I,fun _ => div_pos (h he) hp,?_⟩
    simp_rw [he]
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,← mul_assoc,← sq,hσ,one_mul,
      mul_div_cancel₀ _ hp.ne']
  · push Not at he
    obtain ⟨p,hp⟩ := he
    let Δ := R - ∑ i, σ i
    have hi : ∃ i, 0 ≤ σ i * Δ := by
      by_cases hq : 0 ≤ σ q * Δ
      · exact ⟨q,hq⟩
      have hneg : σ p = -σ q :=
        (sq_eq_sq_iff_eq_or_eq_neg.mp ((hσ p).trans (hσ q).symm)).resolve_left hp
      exact ⟨p,by rw [hneg,neg_mul]; linarith⟩
    obtain ⟨i,hi⟩ := hi
    refine ⟨fun j => 1 + if i = j then σ i * Δ else 0,fun j => ?_,?_⟩
    · dsimp only; split <;> linarith
    simp only [mul_add,mul_one,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte]
    rw [← mul_assoc,← sq,hσ,one_mul]
    unfold Δ
    ring

variable {V X : Type} [Fintype X] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p q : Bool → V) (r t : Bool → ℝ) (u v : Bool → X → ℝ)

private def total (M : Bool → Bool → ℝ) := ∑ b, ∑ c, a G p b * a G q c * M b c

private lemma target (R : ℝ)
    (h : conflict G p q → 0 < sign G (p false) (q false) * R) :
    ∃ M : Bool → Bool → ℝ, (∀ b c, 0 < sign G (p b) (q c) * M b c) ∧
      total G p q M = R := by
  let σ (z : Bool × Bool) := weighted G p q z.1 z.2
  have he : σ (false,false) = sign G (p false) (q false) := by simp [σ,weighted,a]
  obtain ⟨t,ht,ht'⟩ := magnitudes σ (false,false) R (fun _ => weighted_sq G _ _ _ _)
    (fun hσ => by
      rw [he]
      exact h ((conflict_iff G p q).mpr fun b c => (hσ (b,c)).trans he))
  refine ⟨fun b c => sign G (p b) (q c) * t (b,c),fun b c => ?_,?_⟩
  · rw [← mul_assoc,← sq,sign_sq,one_mul]
    exact ht _
  rw [Fintype.sum_prod_type] at ht'
  simpa only [σ,weighted,mul_assoc,total] using ht'

private lemma axis_corrections (D : Bool → Bool → ℝ) (h : total G p q D = 0) :
    ∃ w z : Bool → ℝ, ∀ b c, D b c = w b * k G q c + k G p b * z c := by
  refine ⟨fun b => D b false,fun c => D false c - D false false * k G q c,?_⟩
  rintro (_|_) (_|_) <;> simp [k]
  simp [total,a] at h
  rcases sign_cases G (p false) (p true) with hp|hp <;>
    rcases sign_cases G (q false) (q true) with hq|hq <;>
    rw [hp,hq] at h ⊢ <;> linarith

private def base (b c : Bool) := u b ⬝ᵥ v c - r b - t c

private lemma base_total :
    total G p q (base r t u v) =
      diff G p u ⬝ᵥ diff G q v + residual G p q r t := by
  simp only [total,Fintype.sum_bool,a,Bool.false_eq_true,↓reduceIte,base,diff,residual,sub_dotProduct,
    dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

/-- All four strict signs for two axes. The only restriction is the
displacement inequality in the conflicting case. -/
theorem table (h : conflict G p q → 0 < sign G (p false) (q false) *
    (diff G p u ⬝ᵥ diff G q v + residual G p q r t)) :
    ∃ w z : Bool → ℝ, ∀ b c, 0 < sign G (p b) (q c) *
      (u b ⬝ᵥ v c - r b - t c + w b * k G q c + k G p b * z c) := by
  obtain ⟨M,hM,hM'⟩ := target G p q _ h
  have hD : total G p q (M - base r t u v) = 0 := by
    have he : total G p q M - total G p q (base r t u v) = 0 := by
      rw [base_total,hM',sub_self]
    simpa only [total,Pi.sub_apply,mul_sub,sum_sub_distrib] using he
  obtain ⟨w,z,hz⟩ := axis_corrections G p q _ hD
  refine ⟨w,z,fun b c => ?_⟩
  rw [add_assoc,← hz b c,Pi.sub_apply,Pi.sub_apply,base,add_sub_cancel]
  exact hM b c

end GS.Axes
