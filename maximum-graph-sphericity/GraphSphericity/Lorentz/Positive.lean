import GraphSphericity.Lorentz.Orientation

/-!
# The positive block and its inverse

The future cone gives strict positivity on nonnegative combinations.
Splitting into positive and negative parts gives positive definiteness
and a direct proof that the inverse preserves the nonnegative cone.
-/

noncomputable section
namespace GS.Lorentz.Ordered
open Finset

variable {p q D : ℕ} (P : Ordered p q D)

lemma time_comb (c : Fin p → ℝ) : T (L P.b c) = ∑ j, c j := by
  simp [T_L,P.tb]

private lemma pos_comb {c : Fin p → ℝ} (hc : ∀ j, 0 ≤ c j) (hne : c ≠ 0) :
    0 < B (L P.b c) (L P.b c) := by
  obtain ⟨i,hi⟩ : ∃ i, 0 < c i := by
    by_contra! h
    exact hne (funext fun j => le_antisymm (h j) (hc j))
  have ht : 0 < T (L P.b c) := by
    rw [P.time_comb]
    exact sum_pos' (fun j _ => hc j) ⟨i,mem_univ _,hi⟩
  have hX : 0 < B P.X (L P.b c) := by
    rw [B_L']
    exact sum_pos' (fun j _ => mul_nonneg (hc j) (P.positive_b j).le)
      ⟨i,mem_univ _,mul_pos hi (P.positive_b i)⟩
  by_contra! h
  exact hX.not_ge (future_negative P.witness.neg P.future h ht).le

/-- Positive definiteness of the Gram matrix of the removed part. -/
lemma positive {c : Fin p → ℝ} (hne : c ≠ 0) : 0 < B (L P.b c) (L P.b c) := by
  have he : L P.b c = L P.b (posPart c) - L P.b (negPart c) := by
    rw [← map_sub,← parts]
  rw [he]
  by_cases hp : posPart c = 0
  · have hn : negPart c ≠ 0 := fun e => hne ((parts c).trans (by rw [hp,e,sub_zero]))
    simpa [hp] using P.pos_comb (neg_nn c) hn
  by_cases hn : negPart c = 0
  · simpa [hn] using P.pos_comb (pos_nn c) hp
  rw [B_sub,B_sub',B_sub',B_comm (L P.b (negPart c)) (L P.b (posPart c))]
  linarith only [P.pos_comb (pos_nn c) hp,P.pos_comb (neg_nn c) hn,P.same_b.cross c]

lemma nonneg (c : Fin p → ℝ) : 0 ≤ B (L P.b c) (L P.b c) := by
  by_cases he : c = 0
  · simp [he]
  exact (P.positive he).le

def H : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ) :=
  LinearMap.pi fun j => (dot (P.b j)).comp (L P.b)

lemma injective : Function.Injective P.H := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro c hc
  by_contra! h
  apply (P.positive h).ne'
  rw [B_L']
  exact sum_eq_zero fun j _ => mul_eq_zero_of_right (c j) (congrFun hc j)

def solve : (Fin p → ℝ) ≃ₗ[ℝ] (Fin p → ℝ) :=
  (LinearEquiv.ofBijective P.H ⟨P.injective,LinearMap.injective_iff_surjective.mp P.injective⟩).symm

lemma solve_eq (r : Fin p → ℝ) (j : Fin p) : B (L P.b (P.solve r)) (P.b j) = r j :=
  congrFun (P.solve.symm_apply_apply r) j

lemma onto : Function.Surjective (fun x : V D => fun j => B x (P.b j)) :=
  fun r => ⟨_,funext (P.solve_eq r)⟩

lemma solve_nn {r : Fin p → ℝ} (hr : ∀ j, 0 ≤ r j) (j : Fin p) : 0 ≤ P.solve r j := by
  let c := P.solve r
  have hm : negPart c = 0 := by
    by_contra h
    have hu : 0 ≤ B (L P.b c) (L P.b (negPart c)) := by
      rw [B_L']
      exact sum_nonneg fun i _ => mul_nonneg (neg_nn _ _) ((P.solve_eq r i).symm ▸ hr i)
    have he : L P.b c = L P.b (posPart c) - L P.b (negPart c) := by
      rw [← map_sub,← parts]
    rw [he,B_sub] at hu
    linarith only [hu,P.positive h,P.same_b.cross c]
  have he : c = posPart c := by simpa only [hm,sub_zero] using parts c
  exact (pos_nn c j).trans_eq (congrFun he j).symm

/-- The inverse even dominates the identity on nonnegative data. -/
lemma solve_ge {r : Fin p → ℝ} (hr : ∀ j, 0 ≤ r j) (j : Fin p) : r j ≤ P.solve r j := by
  calc
    _ = ∑ i, P.solve r i * B (P.b i) (P.b j) := (P.solve_eq r j).symm.trans (B_L ..)
    _ ≤ _ := by
      rw [← sum_erase_add _ _ (mem_univ j),P.bb,mul_one]
      exact add_le_of_nonpos_left (sum_nonpos fun i hi =>
        mul_nonpos_of_nonneg_of_nonpos (P.solve_nn hr i)
          (P.same_b i j (mem_erase.mp hi).1).le)

end GS.Lorentz.Ordered
