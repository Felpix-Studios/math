import GraphSphericity.Loss.Pair
import GraphSphericity.Loss.Rows
import GraphSphericity.Midpoint.Matching

/-! # Summing the row costs over the original labels -/
noncomputable section
namespace GS.Loss
open GS.Odd GS.Midpoint Finset
variable {d M m : ℕ} {p : ℝ} {P : Matrix (Fin (2*d+1)) (Fin (2*d+1)) ℝ}

/-- Both endpoints of every pair contribute its reciprocal loss. -/
theorem trace_lower (hp : 0 < p) (h12 : p ≤ 1/12) (hs : P.IsSymm)
    (h0 : ∀ i j, 0 ≤ P i j) (hC : ∀ i j, P i j ≤ C p)
    (R : Matching P (b p) M m) :
    (2*(d:ℝ)+1)*f p + m*D p + 2*H p*R.loss p ≤ quartic p P := by
  have hm (i : Fin M) (u v : Fin (2*d+1)) (hu : ∀ j, P u j ≤ R.c i)
      (hv : P u v = R.c i) :
      f p + H p*(C p/R.c i - 1) ≤ row p P u := by
    refine (paired hp h12 (R.close i) (hC _ _)).trans ?_
    change max (φ₀ p (R.c i ^ 2)) (φ₁ p (R.c i ^ 2)) ≤ row p P u
    rw [← hv]
    exact row_both p hs u v fun j => pow_le_pow_left₀ (h0 u j) ((hu j).trans_eq hv.symm) 2
  have hl := sum_le_sum (s := univ) fun i _ => hm i (R.e (.inl (.inl i)))
    (R.e (.inl (.inr i))) (R.max i) rfl
  have hr := sum_le_sum (s := univ) fun i _ => hm i (R.e (.inl (.inr i)))
    (R.e (.inl (.inl i))) (R.max' i) (hs.apply _ _)
  have ho := sum_le_sum (s := univ) fun i _ =>
    (unmatched hp h12).trans (row_zero p hs (R.e (.inr i)) _ fun j =>
      pow_le_pow_left₀ (h0 _ _) (R.far i j).le 2)
  have hcount : 2*(M:ℝ)+m = 2*d+1 := by exact_mod_cast R.count
  refine le_trans ?_ (row_total p hs h0)
  rw [← Fintype.sum_equiv R.e (fun i => row p P (R.e i)) (row p P) (fun _ => rfl),
    Fintype.sum_sum_type,Fintype.sum_sum_type,← hcount]
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hl hr ho
  unfold Matching.loss
  linarith only [hl,hr,ho]

/-- Lemma 4.1, including the two consequences for the number of unpaired labels. -/
theorem budget (hp : 0 < p) (h12 : p ≤ 1/12) (hdp : 2*(d:ℝ)*p = 1)
    (hs : P.IsSymm) (h0 : ∀ i j, 0 ≤ P i j) (hC : ∀ i j, P i j ≤ C p)
    (hq : quartic p P ≤ E d p) (R : Matching P (b p) M m) :
    2*H p*R.loss p ≤ T p - m*D p ∧ m ≤ 11 ∧ (m:ℝ)*p < 1 := by
  have hu : 2*H p*R.loss p ≤ T p - m*D p := by
    linarith only [trace_lower hp h12 hs h0 hC R,hq,baseline hp hdp]
  have hT : T p ≤ 6 := by unfold T; linarith only [hp,sq_nonneg p]
  have hB := R.loss_nonneg hp hC
  have hH := H_pos hp
  have hm : (m:ℝ) < 13 := by
    linarith only [hu,hT,mul_nonneg (show 0 ≤ 2*H p by positivity) hB,
      mul_le_mul_of_nonneg_left (D_lower hp) (Nat.cast_nonneg m)]
  have hm' : m < 13 := by exact_mod_cast hm
  have hn : m ≤ 11 := by have := R.count; omega
  refine ⟨hu,hn,?_⟩
  linarith only [h12,mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ 11 by exact_mod_cast hn) hp.le]

end GS.Loss
