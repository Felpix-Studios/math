import SphericalCodes.Fixed.Forms

/-!
# Exceptional rows and small supports

An upper bound on signed entries gives a two-sided bilinear estimate.
Its error depends on the total weight of discarded labels and the
largest diagonal error, independently of the number of cells.
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators Classical
open Finset
namespace SC.Fixed.Approx

variable {h : ℕ} {c C ε : ℝ} (A : Approx h c C ε)

def weight (f : A.J → ℝ) := 𝔼 i, f i * A.t i
def diagCost (f : A.J → ℝ) := 𝔼 i, A.e i * (f i ^ 2)

lemma weight_nonneg (f : A.J → ℝ) (hf : ∀ i, 0 ≤ f i) : 0 ≤ A.weight f :=
  expect_nonneg fun i _ => mul_nonneg (hf i) (zero_le_one.trans (A.tge i))

lemma R_form (f g : A.J → ℝ) :
    form A.R f g = c * A.weight f * A.weight g + (𝔼 i, A.e i * (f i * g i)) := by
  have ha : form A.R f g = form (fun i j => c * A.t i * A.t j) f g +
      form (A.delta A.e) f g := by
    simp [R, form, add_mul, expect_add_distrib, mul_add]
  rw [ha, delta_form, form_eq, weight, weight, mul_assoc, Fintype.expect_mul_expect]
  simp only [mul_expect]
  congr 1
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
  ring

lemma R_bound {f g : A.J → ℝ} {u v w z : ℝ} (hc : 0 ≤ c)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hfw : A.weight f ≤ u) (hgw : A.weight g ≤ v)
    (hw : 0 ≤ w) (hz : 0 ≤ z) (hfd : A.diagCost f ≤ w^2) (hgd : A.diagCost g ≤ z^2) :
    form A.R f g ≤ c * u * v + w * z := by
  rw [A.R_form]
  refine add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hfw hc) hgw (A.weight_nonneg _ hg)
      (mul_nonneg hc ((A.weight_nonneg _ hf).trans hfw))) ?_
  have ht := expect_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (A.e i) * f i)
    (fun i => Real.sqrt (A.e i) * g i)
  simp_rw [mul_mul_mul_comm (Real.sqrt _) _ (Real.sqrt _), ← sq, mul_pow,
    Real.sq_sqrt (A.enonneg _)] at ht
  have hd : 0 ≤ A.diagCost g := expect_nonneg fun i _ =>
    mul_nonneg (A.enonneg i) (sq_nonneg _)
  have hh := mul_le_mul hfd hgd hd (sq_nonneg _)
  unfold diagCost at hh
  exact le_of_sq_le_sq ((ht.trans hh).trans (mul_pow w z 2).ge) (mul_nonneg hw hz)

/-- The coefficient budget controls the exceptional labels without
requiring each weight to be uniformly close to one. -/
def Control (f : A.J → ℝ) (w : ℝ) : Prop :=
  0 ≤ w ∧ A.weight (fun i => |f i|) ≤ w ∧ A.diagCost f ≤ w^2

variable {A} {u v : ℝ} {f g : A.J → ℝ}

lemma Control.abs_diag (hf : A.Control f u) : A.diagCost (fun i => |f i|) ≤ u^2 := by
  simpa [diagCost, sq_abs] using hf.2.2

lemma Control.center (hf : A.Control f u) (hc : 0 ≤ c) :
    ‖A.combine A.U (fun i => |f i|)‖ ^ 2 ≤ (c+1) * u^2 := by
  rw [← real_inner_self_eq_norm_sq, A.combine_inner]
  refine (form_mono (A.K_le hc) (fun i => abs_nonneg _) (fun i => abs_nonneg _)).trans ?_
  refine (A.R_bound hc (fun i => abs_nonneg _) (fun i => abs_nonneg _)
    hf.2.1 hf.2.1 hf.1 hf.1 hf.abs_diag hf.abs_diag).trans ?_
  exact le_of_eq (by ring)

lemma Control.B_form (hf : A.Control f u) (hg : A.Control g v) (hc : 0 ≤ c)
    (a b : Bool) : |form (A.B a b) f g| ≤ 9 * (c+1) * u * v := by
  let F i := |f i|
  let G i := |g i|
  have hK : |form A.K F G| ≤ (c+1) * u * v := by
    have hu := hf.1
    have hv := hg.1
    rw [K, ← combine_inner]
    refine (abs_real_inner_le_norm _ _).trans (le_of_sq_le_sq ?_ (by positivity))
    rw [mul_pow]
    have hmul := mul_le_mul (hf.center hc) (hg.center hc) (sq_nonneg _) (by positivity)
    exact hmul.trans (le_of_eq (by ring))
  have hR := A.R_bound hc (f := F) (g := G) (fun i => abs_nonneg _) (fun i => abs_nonneg _)
    hf.2.1 hg.2.1 hf.1 hg.1 hf.abs_diag hg.abs_diag
  refine (form_abs f g (A.B_abs hc a b)).trans ?_
  rw [form_sub, form_scale, form_scale]
  change 5 * form A.R F G - 4 * form A.K F G ≤ _
  linarith [(abs_le.mp hK).1]

variable (A)

lemma avg_weight : (𝔼 i, (A.t i - 1)^2) ≤ ε := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  exact (div_le_iff₀ A.mpos_real).mpr A.tbound

lemma controlled {f : A.J → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hf : (𝔼 i, f i ^ 2) ≤ 1) (hf' : (𝔼 i, |f i|) ≤ u / 2) (he : ε ≤ (u/2)^2) :
    A.Control f u := by
  have hfd : (𝔼 i, A.e i * (f i ^ 2)) ≤ u^2 := by
    refine (avg_mono (g := fun i => (u / 2) ^ 2 * (f i ^ 2)) (fun i =>
      mul_le_mul_of_nonneg_right ((A.emax i).trans he) (sq_nonneg _))).trans ?_
    rw [← mul_expect]
    exact (mul_le_of_le_one_right (sq_nonneg _) hf).trans (by nlinarith [sq_nonneg u])
  refine ⟨hu, ?_, hfd⟩
  have hs := expect_mul_sq_le_sq_mul_sq univ (fun i => |f i|) (fun i => A.t i - 1)
  simp only [sq_abs] at hs
  have ht : 0 ≤ (𝔼 i, (A.t i - 1)^2) := expect_nonneg fun _ _ => sq_nonneg _
  have hle : (𝔼 i, |f i| * (A.t i - 1)) ≤ u / 2 :=
    le_of_sq_le_sq (hs.trans ((mul_le_of_le_one_left ht hf).trans (A.avg_weight.trans he)))
      (by positivity)
  simp only [mul_sub, mul_one, expect_sub_distrib] at hle
  unfold weight
  linarith

lemma control_full {f : A.J → ℝ} (hf : (𝔼 i, f i ^ 2) ≤ 1) (he : ε ≤ 1) :
    A.Control f 2 := by
  apply A.controlled (by norm_num : (0:ℝ) ≤ 2) hf
  · simpa using avg_abs_le_one f hf
  · simpa using he

lemma control_bad {f : A.J → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hf : (𝔼 i, f i ^ 2) ≤ 1) (he : ε ≤ (u/2)^2)
    (p : A.J → Prop) [DecidablePred p]
    (hp : (𝔼 i, if p i then 0 else (1 : ℝ)) ≤ (u/2)^2) (hs : ∀ i, p i → f i = 0) :
    A.Control f u := by
  refine A.controlled hu hf ?_ he
  have h := expect_mul_sq_le_sq_mul_sq univ (fun i => |f i|) (fun i => if p i then 0 else (1:ℝ))
  have hh (i : A.J) : |f i| * (if p i then (0:ℝ) else 1) = |f i| := by
    split <;> simp_all
  simp only [hh, sq_abs, ite_pow, zero_pow (by decide : (2:ℕ) ≠ 0), one_pow] at h
  have ht : 0 ≤ (𝔼 i, if p i then 0 else (1 : ℝ)) := expect_nonneg fun _ _ => by
    split <;> norm_num
  exact le_of_sq_le_sq (h.trans ((mul_le_of_le_one_left ht hf).trans hp)) (by positivity)

end SC.Fixed.Approx
