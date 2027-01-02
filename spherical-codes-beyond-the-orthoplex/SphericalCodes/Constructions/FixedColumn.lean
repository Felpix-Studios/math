import SphericalCodes.Constructions.Scale

/-!
# A fixed column

The centered iteration on h is a contraction on a closed Euclidean ball.
Compactness suffices for existence by minimizing its displacement.
-/

noncomputable section
namespace SC.Constructions

variable {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G] {R : ℝ}
variable {e h g : G → ℝ}

structure Fixed (R : ℝ) (e h : G → ℝ) : Prop where
  even : sym h
  small : len h ≤ 10^8
  eqn : (2 * R^2) • h = (col R e h ⋆ᵣ col R e h) - h ⋆ᵣ h

omit [DecidableEq G] in
lemma small_operator (s : Scale G R) (hh : len h ≤ 10^9) (f : G → ℝ) :
    len (h ⋆ᵣ f) ≤ R^2 / 1000 * len f := by
  refine (s.conv h f).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (len_nn f)
  have hr : 10^12 ≤ R := s.big (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right hh s.pos.le, mul_le_mul_of_nonneg_right hr s.pos.le]

omit [AddCommGroup G] [DecidableEq G] in
lemma scale_abs (s : Scale G R) : |slope R| ≤ 2 :=
  abs_le.mpr ⟨by linarith [s.slope_bounds], s.slope_bounds.2⟩

omit [DecidableEq G] in
lemma initial_operator (p : SignRow R e) (s : Scale G R) (f : G → ℝ) :
    len ((slope R • e) ⋆ᵣ f) ≤ R^2 / 100 * len f := by
  rw [smul_cv, len_smul]
  refine (mul_le_mul (scale_abs s) (p.operator s f) (len_nn _) (by norm_num)).trans ?_
  linarith only [mul_nonneg (sq_nonneg R) (len_nn f)]

lemma col_len (p : SignRow R e) (s : Scale G R) (hh : len h ≤ 10^8) :
    len (col R e h) ≤ 3 * R := by
  have he := col_error p s hh
  have hl := len_add (col R e h - slope R • e) (slope R • e)
  rw [sub_add_cancel, len_smul] at hl
  linarith only [hl, he, mul_le_mul (scale_abs s) (p.len s) (len_nn _) (by norm_num), s.large]

lemma col_operator (p : SignRow R e) (s : Scale G R) (hh : len h ≤ 10^8) (f : G → ℝ) :
    len (col R e h ⋆ᵣ f) ≤ R^2 / 100 * len f := by
  have he := small_operator s (col_error p s hh) f
  rw [sub_cv, smul_cv] at he
  have hl := len_add ((col R e h ⋆ᵣ f) - slope R • (e ⋆ᵣ f)) (slope R • (e ⋆ᵣ f))
  rw [sub_add_cancel, len_smul] at hl
  have hm := mul_le_mul (scale_abs s) (p.operator s f) (len_nn _) (by norm_num)
  linarith only [hl, he, hm, mul_nonneg (sq_nonneg R) (len_nn f)]

omit [DecidableEq G] in
lemma sq_diff_len {f g : G → ℝ}
    (hf : ∀ u, len (f ⋆ᵣ u) ≤ R^2 / 100 * len u)
    (hg : ∀ u, len (g ⋆ᵣ u) ≤ R^2 / 100 * len u) :
    len (f ⋆ᵣ f - g ⋆ᵣ g) ≤ R^2 / 50 * len (f-g) := by
  rw [cv_sq_sub, add_cv]
  refine (len_add _ _).trans ?_
  linarith only [hf (f-g), hg (f-g)]

omit [DecidableEq G] in
lemma ball_operator (s : Scale G R) (hh : len h ≤ 10^8) (u : G → ℝ) :
    len (h ⋆ᵣ u) ≤ R^2 / 100 * len u := by
  linarith only [small_operator s (show len h ≤ 10^9 by linarith) u, mul_nonneg (sq_nonneg R) (len_nn u)]

lemma iterate_bound (p : SignRow R e) (s : Scale G R) (hh : len h ≤ 10^8) :
    len (iterate R e h) ≤ 10^8 := by
  have hr := s.pos
  have hd := sq_diff_len (col_operator p s hh) (initial_operator p s)
  have hd' := hd.trans (mul_le_mul_of_nonneg_left (col_error p s hh) (by positivity))
  have he : len ((slope R • e) ⋆ᵣ (slope R • e)) ≤ 2 * (2 * (10^6 * R^2)) := by
    rw [smul_cv, cv_smul, len_smul, len_smul]
    exact mul_le_mul (scale_abs s) (mul_le_mul (scale_abs s) p.fourth (len_nn _) (by norm_num))
      (mul_nonneg (abs_nonneg _) (len_nn _)) (by norm_num)
  have h₁ := len_add ((col R e h ⋆ᵣ col R e h) - ((slope R • e) ⋆ᵣ (slope R • e)))
    ((slope R • e) ⋆ᵣ (slope R • e))
  rw [sub_add_cancel] at h₁
  have h₂ := (ball_operator s hh h).trans (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [iterate, len_smul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
  refine (len_sub _ _).trans ?_
  linarith only [hd', he, h₁, h₂, sq_nonneg R]

lemma iterate_contract (p : SignRow R e) (s : Scale G R) (hh : len h ≤ 10^8) (hg : len g ≤ 10^8) :
    len (iterate R e h - iterate R e g) ≤ len (h-g) / 2 := by
  have hr := s.pos
  have h₁ := (sq_diff_len (col_operator p s hh) (col_operator p s hg)).trans
    (mul_le_mul_of_nonneg_left (col_sub p s h g) (by positivity))
  have h₂ := sq_diff_len (ball_operator s hh) (ball_operator s hg)
  rw [iterate, iterate, ← smul_sub, len_smul, abs_of_pos (by positivity),
    inv_mul_le_iff₀ (by positivity), sub_sub_sub_comm]
  refine (len_sub _ _).trans ?_
  linarith only [h₁, h₂, mul_nonneg (sq_nonneg R) (len_nn (h-g))]

omit [AddCommGroup G] [DecidableEq G] in
lemma continuous_len : Continuous (len : (G → ℝ) → ℝ) := by
  simp_rw [funext len_sqrt]
  fun_prop

omit [DecidableEq G] in
lemma continuous_conv {X : Type} [TopologicalSpace X] {f g : X → G → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x ↦ f x ⋆ᵣ g x) := by
  apply continuous_pi
  intro i
  simp only [cv_apply]
  fun_prop

lemma continuous_iterate (R : ℝ) (e : G → ℝ) : Continuous (iterate R e) := by
  have hc : Continuous (col R e) := by
    unfold col center raw
    fun_prop
  exact (continuous_const (y := (2 * R^2)⁻¹)).smul ((continuous_conv hc hc).sub
    (continuous_conv (continuous_id : Continuous (id : (G → ℝ) → G → ℝ)) continuous_id))

theorem fixed_exists (p : SignRow R e) (s : Scale G R) : ∃ h, Fixed R e h := by
  let S := {f : G → ℝ | len f ≤ 10^8 ∧ sym f}
  have hs : IsClosed S := by
    refine (isClosed_le continuous_len continuous_const).inter ?_
    change IsClosed {f : G → ℝ | ∀ i, f (-i) = f i}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ ↦ isClosed_eq (continuous_apply _) (continuous_apply _)
  have hk : IsCompact S := by
    apply (isCompact_Icc (a := fun _ : G ↦ -(10:ℝ)^8) (b := fun _ ↦ (10:ℝ)^8)).of_isClosed_subset hs
    intro f hf
    exact ⟨fun i ↦ (abs_le.mp ((len_apply f i).trans hf.1)).1,
      fun i ↦ (abs_le.mp ((len_apply f i).trans hf.1)).2⟩
  have hn : S.Nonempty := ⟨0, by simp [S, sym]⟩
  have hc : Continuous (fun f ↦ len (iterate R e f - f)) :=
    continuous_len.comp ((continuous_iterate R e).sub continuous_id)
  obtain ⟨h, hh, hm⟩ := hk.exists_isMinOn hn hc.continuousOn
  have he := col_sym p hh.2
  have hg : iterate R e h ∈ S := ⟨iterate_bound p s hh.1, ((he.cv he).sub (hh.2.cv hh.2)).smul _⟩
  have hfix : iterate R e h = h := by
    by_contra hne
    have hpos := len_pos.mpr (sub_ne_zero.mpr hne)
    have hle := (hm hg).trans (iterate_contract p s hg.1 hh.1)
    exact (not_le_of_gt (half_lt_self hpos)) hle
  refine ⟨h, hh.2, hh.1, ?_⟩
  have hr := s.pos
  have hmul := congrArg (fun x : G → ℝ ↦ (2 * R^2) • x) hfix.symm
  simpa only [iterate, smul_smul, mul_inv_cancel₀ (by positivity : 2*R^2 ≠ 0), one_smul] using hmul

end SC.Constructions
