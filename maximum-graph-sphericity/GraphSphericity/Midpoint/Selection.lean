import GraphSphericity.Midpoint.Cut
import GraphSphericity.Spectral.Shift

/-! # Independent columns and a dependence modulo their span -/

noncomputable section
namespace GS.Midpoint
open EndStatement GS.Spectral GS.Odd Matrix Finset
open scoped RealInnerProductSpace

variable {d m k M : ℕ} {s p μ : ℝ}

lemma subcode {ι κ : Type} {x : ι → Space d}
    (hx : Code x s) {f : κ → ι} (hf : Function.Injective f) : Code (x ∘ f) s :=
  ⟨fun i => hx.1 (f i), fun i j hne => hx.2 (f i) (f j) (hf.ne hne)⟩

/-- The larger side of a weighted cut contains enough well-conditioned columns. -/
theorem select {Z : Fin m → Space d} (hz : Code Z s) (hs : 0 < s) (hs' : s < 1)
    (he : s/(1-s) = p) (hk : 2*k = m+1) :
    ∃ u : Fin k → Fin m, Function.Injective u ∧ ∀ a : Fin k → ℝ,
      (1-s)*(1-m*p)/2 * (∑ i, a i^2) ≤ ‖∑ i, a i • Z (u i)‖^2 := by
  have hc := cut _ (shift_h s Z) (shift_nonneg hz hs') (shift_diag s Z) (shift_upper hz hs hs')
  rw [Fintype.card_fin, ← hk, Nat.mul_div_cancel_left _ (by decide : 0 < 2), he] at hc
  obtain ⟨u,hu,ha⟩ := hc
  refine ⟨u,hu,fun a => ?_⟩
  have h := ha a
  rw [shift_submatrix s Z u hu, shift_dot (subcode hz hu) hs'] at h
  have ht := sub_pos.mpr hs'
  have hq : (1-m*p)/2 * (a ⬝ᵥ a) ≤ (1-s)⁻¹ * (a ⬝ᵥ (gram ℝ (Z ∘ u) *ᵥ a)) := by
    linarith only [h,mul_nonneg (div_pos hs ht).le (sq_nonneg (∑ i, a i))]
  rw [← div_eq_inv_mul, le_div_iff₀ ht] at hq
  have hnorm : ‖∑ i, a i • Z (u i)‖^2 = a ⬝ᵥ (gram ℝ (Z ∘ u) *ᵥ a) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [real_inner_smul_left,inner_sum,real_inner_smul_right,mulVec,dotProduct,gram_apply,
      Function.comp_apply,mul_sum,mul_comm,mul_left_comm]
  rw [hnorm,show (∑ i, a i^2) = a ⬝ᵥ a by simp [dotProduct,sq]]
  linarith only [hq]

/-- As the columns Y are independent, any dependence among D and Y uses D.
This is a dependence of the D after orthogonal projection away from Y. -/
theorem dependence (D : Fin M → Space d) {Y : Fin k → Space d}
    (hμ : 0 < μ) (hY : ∀ a : Fin k → ℝ, μ * (∑ i, a i^2) ≤ ‖∑ i, a i • Y i‖^2)
    (hd : d < M+k) :
    ∃ (r : Fin M → ℝ) (h : Fin k → ℝ),
      (∑ i, r i • D i) = ∑ j, h j • Y j ∧ 0 < ∑ i, |r i| := by
  have hn : ¬ LinearIndependent ℝ (Sum.elim D Y) := by
    intro hi
    have he := hi.fintype_card_le_finrank
    simp only [Fintype.card_sum,Fintype.card_fin,finrank_euclideanSpace_fin] at he
    exact hd.not_ge he
  rw [Fintype.linearIndependent_iff] at hn
  push Not at hn
  obtain ⟨c,hc,i,hi⟩ := hn
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] at hc
  refine ⟨fun i => c (.inl i),fun j => -c (.inr j),?_,?_⟩
  · simpa only [neg_smul,sum_neg_distrib] using eq_neg_of_add_eq_zero_left hc
  by_contra! hb
  have hz (i : Fin M) : c (.inl i) = 0 := by
    have h := single_le_sum (f := fun j : Fin M => |c (.inl j)|)
      (fun _ _ => abs_nonneg _) (mem_univ i)
    exact abs_nonpos_iff.mp (h.trans hb)
  simp only [hz,zero_smul,sum_const_zero,zero_add] at hc
  cases i with
  | inl i => exact hi (hz _)
  | inr j =>
    have h := hY (fun j => c (.inr j))
    rw [hc,norm_zero] at h
    have ht := single_le_sum (f := fun j : Fin k => c (.inr j)^2)
      (fun _ _ => sq_nonneg _) (mem_univ j)
    have hp := mul_pos hμ ((sq_pos_of_ne_zero hi).trans_le ht)
    linarith only [hp,h]

end GS.Midpoint
