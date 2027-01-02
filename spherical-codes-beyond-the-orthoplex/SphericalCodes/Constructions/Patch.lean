import SphericalCodes.Constructions.Window

/-!
# Changing a short interval

The length of the interval is comparable to √m. Arbitrary sign changes
on it preserve the fourth moment bound. Leaving a small collection of
groups unchanged has little effect on the cubic.
-/

noncomputable section
namespace SC.Constructions
variable {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G] {R : ℝ}
variable {T : Finset G} {b u v f g : G → ℝ}

structure OnPatch (T : Finset G) (v : G → ℝ) : Prop where
  small : ∀ i, |v i| ≤ 1
  zero : ∀ i ∉ T, v i = 0

omit [AddCommGroup G] [DecidableEq G] in
lemma OnPatch.mass (h : OnPatch T v) : SC.Constructions.mass v ≤ T.card := by
  rw [SC.Constructions.mass, ← Finset.sum_subset (Finset.subset_univ T)
    (fun i _ hi ↦ by simp [h.zero i hi])]
  simpa using sum_bound (T := T) (f := fun i ↦ |v i|) (c := 1) (fun i _ ↦ h.small i)

omit [DecidableEq G] in
lemma OnPatch.square (h : OnPatch T v) (s : Scale G R) (ht : (T.card:ℝ) ≤ 10^21*R) :
    len (v ⋆ᵣ v) ≤ R^2 := by
  have hp := s.pos
  have hv : len v ^ 2 ≤ T.card := by
    rw [len_sq]
    apply le_trans _ h.mass
    apply Finset.sum_le_sum
    intro i _
    rw [← sq_abs]
    exact pow_le_of_le_one (abs_nonneg _) (h.small i) (by norm_num)
  apply le_of_sq_le_sq _ (sq_nonneg _)
  calc
    _ ≤ (len v * SC.Constructions.mass v)^2 := pow_le_pow_left₀ (len_nn _) (len_cv_mass _ _) 2
    _ ≤ (10^21*R) * (10^21*R)^2 := by
      rw [mul_pow]
      exact mul_le_mul (hv.trans ht)
        (pow_le_pow_left₀ (mass_nn _) (h.mass.trans ht) 2) (sq_nonneg _) (by positivity)
    _ ≤ _ := by
      have hl : 10^63 ≤ R := s.big (by norm_num)
      linarith only [mul_le_mul_of_nonneg_right hl (pow_nonneg hp.le 3)]

omit [DecidableEq G] in
lemma len_mixed_sq (hb : sym b) (hv : sym v) :
    len (b ⋆ᵣ v) ^ 2 ≤ len (b ⋆ᵣ b) * len (v ⋆ᵣ v) := by
  rw [len_sq_dot, ← hb.dot_cv v, ← cv_assoc, cv_comm (b ⋆ᵣ b) v, hv.dot_cv v, dotProduct_comm]
  exact (le_abs_self _).trans (abs_dot _ _)

omit [DecidableEq G] in
lemma patch_fourth (s : Scale G R) (ht : (T.card:ℝ) ≤ 10^21*R)
    (hb : sym b) (hv : sym v) (hl : len (b ⋆ᵣ b) ≤ 10^3*R^2)
    (h : OnPatch T v) : len ((b+v) ⋆ᵣ (b+v)) ≤ 10^6*R^2 := by
  have hu := h.square s ht
  have hd : len (b ⋆ᵣ v) ≤ 10^3*R^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (len_mixed_sq hb hv).trans ((mul_le_mul hl hu (len_nn _) (by positivity)).trans ?_)
    linarith only [show 0 ≤ R^4 by positivity]
  rw [add_cv, cv_add, cv_add, cv_comm v b]
  refine (len_add _ _).trans ((add_le_add (len_add _ _) (len_add _ _)).trans ?_)
  linarith only [hl, hu, hd, sq_nonneg R]

omit [DecidableEq G] in
lemma cubic_add (hb : sym b) (hv : sym v) :
    cubic (b+v) = cubic b + cubic v + 3 * (b ⬝ᵥ (v ⋆ᵣ v)) + 3 * (v ⬝ᵥ (b ⋆ᵣ b)) := by
  have h₁ : b ⬝ᵥ (v ⋆ᵣ v) = v ⬝ᵥ (b ⋆ᵣ v) := by
    rw [hv.dot_cv b, cv_comm v b, dotProduct_comm]
  have h₂ : v ⬝ᵥ (b ⋆ᵣ b) = b ⬝ᵥ (b ⋆ᵣ v) := by
    rw [hb.dot_cv v, dotProduct_comm]
  simp only [cubic, add_cv, cv_add, cv_comm v b, add_dotProduct, dotProduct_add]
  linarith only [h₁,h₂]

omit [DecidableEq G] in
lemma cubic_sub (hb : sym b) (hv : sym v) :
    cubic (b-v) = cubic b - cubic v + 3 * (b ⬝ᵥ (v ⋆ᵣ v)) - 3 * (v ⬝ᵥ (b ⋆ᵣ b)) := by
  rw [sub_eq_add_neg, cubic_add hb (by intro i; simp [hv i])]
  have he : (-v) ⋆ᵣ (-v) = v ⋆ᵣ v := by ext; simp [cv_apply]
  simp only [cubic, he, neg_dotProduct]
  ring

omit [AddCommGroup G] [DecidableEq G] in
lemma OnPatch.dot (h : OnPatch T v) (u : G → ℝ) :
    |v ⬝ᵥ u| ≤ ∑ i ∈ T, |u i| := by
  rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ T) (fun i _ hi ↦ by simp [h.zero i hi])]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (h.small i)

omit [DecidableEq G] in
lemma patch_cross (hf : ∀ i, |f i| ≤ 1) (hb : ∀ i, |b i| ≤ 1)
    (hd : OnPatch T (g-b)) (hd' : OnPatch T (f-b)) (i : G) :
    |(g ⋆ᵣ f) i| ≤ |(b ⋆ᵣ b) i| + 2 * T.card := by
  have ha := cv_abs_mass hf (g-b) i
  have hc := cv_abs_mass hb (f-b) i
  rw [cv_comm, sub_cv, Pi.sub_apply, abs_le] at ha
  rw [cv_sub, Pi.sub_apply, abs_le] at hc
  rw [abs_le]
  constructor <;> linarith only [ha, hc, hd.mass, hd'.mass, neg_le_abs ((b ⋆ᵣ b) i),
    le_abs_self ((b ⋆ᵣ b) i)]

omit [DecidableEq G] in
lemma patch_cubic_change (s : Scale G R) (ht : (T.card:ℝ) ≤ 10^21*R)
    (hc : (∑ i ∈ T, |(b ⋆ᵣ b) i|) ≤ 10^28 * R^2)
    (hf : sym f) (hg : sym g) (hf₁ : ∀ i, |f i| ≤ 1) (hg₁ : ∀ i, |g i| ≤ 1)
    (hb : ∀ i, |b i| ≤ 1) (hd : OnPatch T (f-b)) (hd' : OnPatch T (g-b))
    {U : Finset G} (hu : U ⊆ T) (hsize : (U.card:ℝ) ≤ 4*R) (he : ∀ i ∉ U, f i = g i) :
    |cubic f - cubic g| ≤ 10^30*R^2 := by
  have hp := s.pos
  have sumC : ∑ i ∈ U, |(b ⋆ᵣ b) i| ≤ 10^28 * R^2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ ↦ abs_nonneg _)).trans hc
  rw [cubic_diff hf hg, dotProduct, ← Finset.sum_subset (Finset.subset_univ U)
    (fun i _ hi ↦ by simp [he i hi])]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ U, 2 * (3 * |(b ⋆ᵣ b) i| + 6 * T.card) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, Pi.sub_apply, Pi.add_apply, Pi.add_apply]
      have h : |f i - g i| ≤ 2 := (abs_sub _ _).trans (by linarith only [hf₁ i, hg₁ i])
      apply mul_le_mul h _ (abs_nonneg _) (by norm_num)
      apply (abs_add_le _ _).trans
      apply (add_le_add (abs_add_le _ _) le_rfl).trans
      linarith only [patch_cross hf₁ hb hd hd i, patch_cross hg₁ hb hd hd' i,
        patch_cross hg₁ hb hd' hd' i]
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      linarith only [sumC, mul_le_mul hsize ht (Nat.cast_nonneg _) (by positivity), sq_nonneg R]

end SC.Constructions
