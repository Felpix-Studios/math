import SphericalCodes.Constructions.Rows

/-!
# Column estimates for the balanced construction

Write R = √m. We use scaled columns v = m V and h = m H.
All numerical constants in this section are absolute. Their sizes
are chosen for simple inequalities, and give no practical cutoff.
-/

noncomputable section
namespace SC.Constructions
open Matrix
variable {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G] {R : ℝ}

/-- The two facts about the scale used in the construction. -/
structure Scale (G : Type) [Fintype G] (R : ℝ) : Prop where
  card : (Fintype.card G : ℝ) = R^2
  large : 10^120 ≤ R

/-- The sign column and the fourth moment estimate for its circulant. -/
structure SignRow (R : ℝ) (e : G → ℝ) : Prop where
  even : sym e
  zero : e 0 = 0
  signs : ∀ i, i ≠ 0 → |e i| = 1
  balance : |∑ i, e i| ≤ 3
  fourth : len (e ⋆ᵣ e) ≤ 10^6 * R^2

/-- Bounds only on the offsets that actually change are needed. -/
structure Step (R : ℝ) (e e' : G → ℝ) : Prop where
  balanced : ∑ i, e' i = ∑ i, e i
  sparse : mass (e'-e) ≤ 8
  changed : ∀ i, e' i ≠ e i → |(e ⋆ᵣ e) i| ≤ 10^30 * R

def slope (R : ℝ) : ℝ := 2 - 10^45 / R^3

def off (G : Type) [Fintype G] [AddCommGroup G] [DecidableEq G] (i : G) : ℝ :=
  if i = 0 then 0 else ((Fintype.card G : ℝ) - 1)⁻¹

def center (f : G → ℝ) : G → ℝ := f - (∑ i, f i) • off G

def raw (R : ℝ) (e h : G → ℝ) : G → ℝ := slope R • e - e*h

def rowError (R : ℝ) (e h : G → ℝ) := ∑ i, raw R e h i

def col (R : ℝ) (e h : G → ℝ) := center (raw R e h)

def iterate (R : ℝ) (e h : G → ℝ) : G → ℝ :=
  (2 * R^2)⁻¹ • ((col R e h ⋆ᵣ col R e h) - h ⋆ᵣ h)

namespace Scale
variable (s : Scale G R)

include s

omit [AddCommGroup G] [DecidableEq G] in
lemma big {c : ℝ} (hc : c ≤ 10^120) : c ≤ R := hc.trans s.large

omit [AddCommGroup G] [DecidableEq G] in
lemma pos : 0 < R := lt_of_lt_of_le (by norm_num) s.large

omit [AddCommGroup G] [DecidableEq G] in
lemma card_sqrt : Real.sqrt (Fintype.card G) = R := by
  rw [s.card, Real.sqrt_sq s.pos.le]

omit [AddCommGroup G] [DecidableEq G] in
lemma sq_large : 10^120 ≤ R^2 :=
  s.large.trans (le_self_pow₀ (s.big (by norm_num)) (by norm_num))

omit [AddCommGroup G] [DecidableEq G] in
lemma slope_bounds : 1 ≤ slope R ∧ slope R ≤ 2 := by
  have hp := s.pos
  have h₃ : 10^45 ≤ R^3 := (s.big (by norm_num)).trans
    (le_self_pow₀ (s.big (by norm_num)) (by norm_num))
  have : 10^45 / R^3 ≤ 1 := (div_le_one (by positivity)).mpr h₃
  unfold slope
  constructor <;> linarith [show 0 ≤ (10:ℝ)^45/R^3 by positivity]

omit [AddCommGroup G] [DecidableEq G] in
lemma mass (f : G → ℝ) : SC.Constructions.mass f ≤ R * len f := by
  simpa only [s.card_sqrt] using mass_le_len f

omit [DecidableEq G] in
lemma conv (f g : G → ℝ) : len (f ⋆ᵣ g) ≤ len f * (R * len g) := by
  simpa only [s.card_sqrt] using len_cv f g

lemma off_total : ∑ i, off G i = 1 := by
  let a : ℝ := ((Fintype.card G : ℝ) - 1)⁻¹
  have he (i : G) : off G i = a - if i = 0 then a else 0 := by
    unfold off a
    split <;> simp
  have hp : 0 < R^2 - 1 := by linarith [s.sq_large]
  simp only [he, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, a, s.card]
  field_simp

lemma off_dot (f : G → ℝ) (h : f 0 = 0) :
    f ⬝ᵥ off G = (∑ i, f i) / (R^2 - 1) := by
  rw [dotProduct, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = 0
  · simp [hi, h]
  · simp [off, hi, s.card, div_eq_mul_inv]

lemma off_len : len (off G) ≤ 2 / R := by
  have hr := s.pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [len_sq_dot, s.off_dot _ (by simp [off]), s.off_total]
  have hp : 0 < R^2 - 1 := by linarith [s.sq_large]
  field_simp
  linarith [s.sq_large]

lemma center_total (f : G → ℝ) : ∑ i, center f i = 0 := by
  simp only [center, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, s.off_total, mul_one, sub_self]

lemma center_len (f : G → ℝ) (h : f 0 = 0) : len (center f) ≤ len f := by
  apply le_of_sq_le_sq _ (len_nn _)
  rw [len_sq_dot, len_sq_dot, center, sub_dotProduct, dotProduct_sub, dotProduct_smul,
    smul_dotProduct, dotProduct_sub, dotProduct_smul, dotProduct_comm (off G) f,
    s.off_dot f h, s.off_dot _ (by simp [off]), s.off_total, smul_eq_mul, smul_eq_mul,
    smul_eq_mul]
  have hp : 0 < R^2 - 1 := by linarith [s.sq_large]
  field_simp
  nlinarith [sq_nonneg (∑ i, f i)]

end Scale

variable {e e' h g : G → ℝ}

omit [DecidableEq G] in
lemma SignRow.abs (p : SignRow R e) (i : G) : |e i| ≤ 1 := by
  by_cases hi : i = 0
  · simp [hi, p.zero]
  · exact (p.signs _ hi).le

omit [DecidableEq G] in
lemma SignRow.len (p : SignRow R e) (s : Scale G R) : SC.Constructions.len e ≤ R := by
  rw [← s.card_sqrt, len_sqrt]
  apply Real.sqrt_le_sqrt
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦
    (show e i ^ 2 ≤ 1 by simpa using (sq_le_sq.mpr (show |e i| ≤ |(1:ℝ)| by simpa using p.abs i))))).trans_eq
      (by simp)

omit [DecidableEq G] in
lemma SignRow.operator (p : SignRow R e) (s : Scale G R) (f : G → ℝ) :
    SC.Constructions.len (e ⋆ᵣ f) ≤ R^2 / 1000 * SC.Constructions.len f := by
  have hr := s.pos
  have hf := len_nn f
  apply le_of_sq_le_sq _ (by positivity)
  refine (p.even.len_cv_sq f).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  calc
    _ ≤ R * (10^6 * R^2) := (s.mass _).trans (mul_le_mul_of_nonneg_left p.fourth hr.le)
    _ ≤ _ := by
      have hl : 10^12 ≤ R := s.big (by norm_num)
      linarith only [mul_nonneg (sub_nonneg.mpr hl) (pow_nonneg hr.le 3)]

lemma center_sub (f g : G → ℝ) : center f - center g = center (f-g) := by
  simp only [center, Pi.sub_apply, Finset.sum_sub_distrib, sub_smul]
  abel

lemma center_sym (h : sym g) : sym (center g) := by
  apply h.sub
  apply sym.smul
  intro i
  simp [off]

lemma col_sym (p : SignRow R e) (hh : sym h) : sym (col R e h) :=
  center_sym ((p.even.smul _).sub (p.even.mul hh))

lemma col_zero (p : SignRow R e) (h : G → ℝ) : col R e h 0 = 0 := by
  simp [col, center, raw, p.zero, off]

lemma col_sub (p : SignRow R e) (s : Scale G R) (h g : G → ℝ) :
    len (col R e h - col R e g) ≤ len (h-g) := by
  rw [col, col, center_sub]
  refine (s.center_len _ (by simp [raw, p.zero])).trans ?_
  apply len_mono
  intro i
  simp only [raw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
  rw [show slope R * e i - e i * h i - (slope R * e i - e i * g i) =
    -(e i * (h i - g i)) by ring, abs_neg, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (p.abs _)

lemma col_error (p : SignRow R e) (s : Scale G R) (hh : len h ≤ 10^8) :
    len (col R e h - slope R • e) ≤ 10^9 := by
  have hp := s.pos
  have hs : |slope R| ≤ 2 := abs_le.mpr ⟨by linarith [s.slope_bounds], s.slope_bounds.2⟩
  have he : col R e 0 - slope R • e = -((slope R * ∑ i, e i) • off G) := by
    simp [col, center, raw, ← Finset.mul_sum]
  have h₁ : len (col R e 0 - slope R • e) ≤ 6 := by
    rw [he, len, WithLp.toLp_neg, norm_neg]
    change len _ ≤ _
    rw [len_smul, abs_mul]
    have hle : 2 / R ≤ 1 := (div_le_one hp).mpr (s.big (by norm_num))
    calc
      |slope R| * |∑ i, e i| * len (off G) ≤ 2 * 3 * 1 :=
        mul_le_mul (mul_le_mul hs p.balance (abs_nonneg _) (by norm_num))
          (s.off_len.trans hle) (len_nn _) (by norm_num)
      _ ≤ 6 := by norm_num
  rw [show col R e h - slope R • e = (col R e h - col R e 0) + (col R e 0 - slope R • e) by abel]
  refine (len_add _ _).trans ?_
  have h₂ := col_sub p s h 0
  rw [sub_zero] at h₂
  linarith

end SC.Constructions
