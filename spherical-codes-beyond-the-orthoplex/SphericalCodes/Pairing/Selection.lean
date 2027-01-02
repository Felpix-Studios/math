import SphericalCodes.Pairing.Cut
import SphericalCodes.Pairing.Positive
import SphericalCodes.Pairing.Basic

/-!
# Selecting half of the exceptional columns

Apply the cut to the off-diagonal deficits, scaled by a positive vector
obtained from a diagonally perturbed Gram matrix. This gives a uniform
lower bound directly, without diagonalizing the exceptional block.
-/

noncomputable section
namespace SC.Selection
open Matrix Finset EndStatement
open scoped RealInnerProductSpace
variable {d b : ℕ} {s : ℝ} {ι : Type} [Fintype ι]

def centered (Y : ι → Space d) (s : ℝ) : Matrix ι ι ℝ :=
  .of fun i j => ⟪Y i,Y j⟫ - s

def lin (Y : ι → Space d) (u : ι → ℝ) : Space d := ∑ i, u i • Y i

theorem form (Y : ι → Space d) (u v : ι → ℝ) :
    u ⬝ᵥ (centered Y s *ᵥ v) = ⟪lin Y u,lin Y v⟫ - s * (∑ i, u i) * ∑ j, v j := by
  simp only [centered, dotProduct, mulVec, of_apply, lin, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, mul_sum, sum_mul, ← sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

private def Q (Y : Fin b → Space d) (s : ℝ) (i j : Fin b) : ℝ :=
  if i = j then 0 else s - ⟪Y i, Y j⟫

private theorem weight (Y : Fin b → Space d) (h : Code Y s) (hs : 0 < s)
    (hb : b*s ≤ 0.01) :
    ∃ z : Fin b → ℝ, (∀ i, 0 < z i) ∧ ∀ i, ∑ j, Q Y s i j * z j ≤ 1.1 * z i := by
  let A := centered Y s + (0.1:ℝ) • (1 : Matrix (Fin b) (Fin b) ℝ)
  have hlo (u : Fin b → ℝ) : 0.09 * (∑ i, u i ^ 2) ≤ u ⬝ᵥ (A *ᵥ u) := by
    rw [show A = _ from rfl, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, form,
      dotProduct_smul, smul_eq_mul]
    have hu : (∑ i, u i)^2 ≤ b * ∑ i, (u i)^2 := by
      simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin b => (1:ℝ)) u
    have hq : u ⬝ᵥ u = ∑ i, u i ^ 2 := by simp [dotProduct,sq]
    rw [hq, real_inner_self_eq_norm_sq]
    nlinarith only [sq_nonneg ‖lin Y u‖, mul_le_mul_of_nonneg_left hu hs.le,
      mul_le_mul_of_nonneg_right hb (sum_nonneg (s := univ) fun i _ => sq_nonneg (u i))]
  have hoff (i j : Fin b) (hij : i ≠ j) : A i j ≤ 0 := by
    simp [A, centered, one_apply, hij, h.2 i j hij]
  obtain ⟨z, hz, hn⟩ := Positive.solve (by norm_num : (0:ℝ) < 0.09) hlo hoff (fun _ => 1)
    (fun _ => zero_le_one)
  have heq (i : Fin b) : ∑ j, Q Y s i j * z j = (1.1-s) * z i - 1 := by
    have ha (j : Fin b) : Q Y s i j * z j =
        (if i = j then (1.1-s) * z j else 0) - A i j * z j := by
      by_cases hij : i = j
      · subst j
        simp only [Q, ↓reduceIte, A, centered, Matrix.add_apply, of_apply, h.1, Matrix.smul_apply,
          one_apply, smul_eq_mul]
        ring
      simp [Q, A, centered, one_apply, hij]; ring
    simp_rw [ha, sum_sub_distrib, Fintype.sum_ite_eq]
    rw [show (∑ j, A i j * z j) = 1 from congrFun hz i]
  have hle (i : Fin b) : (1.1 - s) * z i ≤ 1.1 * z i := by nlinarith [hn i]
  refine ⟨z, fun i => ?_, fun i => by rw [heq]; linarith [hle i]⟩
  have hw : 0 ≤ ∑ j, Q Y s i j * z j := by
    refine sum_nonneg fun j _ => mul_nonneg ?_ (hn _)
    unfold Q; split
    · exact le_rfl
    · exact sub_nonneg.mpr (h.2 _ _ ‹_›)
  linarith [heq i, hle i]

theorem select (Y : Fin b → Space d) (h : Code Y s) (hs : 0 < s) (hs' : s ≤ 0.01)
    (hb : b*s ≤ 0.01) :
    ∃ e : Fin ((b+1)/2) ↪ Fin b, ∀ u : Fin ((b+1)/2) → ℝ,
      0.4 * (∑ i, u i ^ 2) ≤ u ⬝ᵥ (centered (Y ∘ e) s *ᵥ u) := by
  obtain ⟨z,hz,hr⟩ := weight Y h hs hb
  have hn (i j : Fin b) : 0 ≤ Q Y s i j := by
    unfold Q; split
    · exact le_rfl
    · exact sub_nonneg.mpr (h.2 _ _ ‹_›)
  have hsym (i j : Fin b) : Q Y s i j = Q Y s j i := by
    by_cases e : i = j
    · subst j; rfl
    simp only [Q, if_neg e, if_neg (Ne.symm e), real_inner_comm (Y i)]
  let w := fun i j => Q Y s i j * z j * z i
  obtain ⟨e,he⟩ := Cut.select (l := (b+1)/2) (by simp) w
    (by intro i j; unfold w; rw [hsym i j]; ring)
    (by simp [w,Q]) (fun i j => mul_nonneg (mul_nonneg (hn _ _) (hz _).le) (hz _).le)
  have hr' (i) : ∑ j, Q Y s (e i) (e j) * z (e j) ≤ 0.55 * z (e i) := by
    have hh := he i
    simp only [w, ← sum_mul] at hh
    apply le_of_mul_le_mul_right _ (hz (e i))
    linarith only [hh, mul_le_mul_of_nonneg_right (hr (e i)) (hz (e i)).le]
  refine ⟨e, fun u => ?_⟩
  have hl := Positive.scaled (fun i j => hn (e i) (e j)) (fun i j => hsym (e i) (e j))
    (z ∘ e) (fun i => hz _) hr' u
  have H (i j) : u i * (centered (Y ∘ e) s i j * u j) =
      (if i = j then (1-s)*u j^2 else 0) - Q Y s (e i) (e j)*u i*u j := by
    by_cases hij : i = j
    · subst j; simp only [centered, of_apply, Function.comp_apply, h.1, Q, ↓reduceIte]; ring
    simp [centered,Q,hij]; ring
  simp only [dotProduct, mulVec, mul_sum, H, sum_sub_distrib, Fintype.sum_ite_eq]
  simp only [← mul_sum]
  nlinarith only [hl, sum_nonneg (s := univ) (fun i _ => sq_nonneg (u i)), mul_le_mul_of_nonneg_right hs'
    (sum_nonneg (s := univ) fun i _ => sq_nonneg (u i))]

end SC.Selection
