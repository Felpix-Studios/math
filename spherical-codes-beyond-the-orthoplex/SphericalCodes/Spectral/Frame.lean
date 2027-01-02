import SphericalCodes.Constructions.Character

/-! # A tight frame on an affine plane

Remove the all-ones row of a Paley Hadamard matrix. Place its remaining
rows on the points of each line in a chosen collection of parallel classes.
-/

noncomputable section
namespace SC.Spectral.Frame
open Matrix Finset SC.Constructions

variable {F L : Type} [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
private theorem char_ne_two (h : Fintype.card F % 4 = 3) : ringChar F ≠ 2 := by
  intro he
  have := FiniteField.even_card_of_char_two he
  omega

theorem char_skew (h : Fintype.card F % 4 = 3) : (charMatrix F)ᵀ = -charMatrix F := by
  have hodd : Odd (Fintype.card F / 2) := ⟨Fintype.card F / 4, by omega⟩
  rw [char_transpose (char_ne_two h), hodd.neg_one_pow, neg_one_smul]

private def core (F : Type) [Field F] [Fintype F] [DecidableEq F] :=
  charMatrix F - (1 : Matrix F F ℝ)

private theorem core_rows (h : Fintype.card F % 4 = 3) :
    core F * (core F)ᵀ = ((Fintype.card F : ℝ) + 1) • (1 : Matrix F F ℝ) - ones F := by
  unfold core
  rw [transpose_sub, transpose_one, sub_mul, mul_sub, one_mul, mul_one,
    char_mul_transpose (char_ne_two h), char_skew h, add_smul, one_smul]
  abel

private theorem core_cols (h : Fintype.card F % 4 = 3) :
    (core F)ᵀ * core F = ((Fintype.card F : ℝ) + 1) • (1 : Matrix F F ℝ) - ones F := by
  rw [← core_rows h]
  unfold core
  rw [transpose_sub, transpose_one, char_skew h]
  noncomm_ring

private theorem core_sum (h : Fintype.card F % 4 = 3) (j : F) : ∑ i, core F i j = -1 := by
  have he (i : F) : charMatrix F i j = -charMatrix F j i := by
    exact congrArg (fun A => A j i) (char_skew h)
  simp [core, he, sum_sub_distrib, one_apply, char_row (char_ne_two h)]

/-- The Hadamard matrix without the first row. -/
def signs (F : Type) [Field F] [Fintype F] [DecidableEq F] : Matrix F (Option F) ℝ :=
  .of fun i => fun
    | none => 1
    | some j => core F i j

theorem signs_abs (i : F) (a : Option F) : |signs F i a| = 1 := by
  cases a with
  | none => simp [signs]
  | some j =>
    by_cases h : i = j
    · simp [h, signs, core]
    rcases char_sign h with he | he <;> simp [signs, core, one_apply, h, he]

theorem signs_rows (h : Fintype.card F % 4 = 3) (i j : F) :
    ∑ a, signs F i a * signs F j a = if i = j then Fintype.card F + (1:ℝ) else 0 := by
  rw [Fintype.sum_option]
  change 1 * 1 + (core F * (core F)ᵀ) i j = _
  rw [core_rows h, Matrix.sub_apply, Matrix.smul_apply, one_apply, ones_apply, smul_eq_mul]
  split <;> ring

theorem signs_cols (h : Fintype.card F % 4 = 3) (a b : Option F) :
    ∑ i, signs F i a * signs F i b = if a = b then (Fintype.card F : ℝ) else -1 := by
  cases a <;> cases b
  · simp [signs]
  · simp [signs, core_sum h]
  · simp [signs, core_sum h]
  next a b =>
    change ((core F)ᵀ * core F) a b = _
    rw [core_cols h, Matrix.sub_apply, Matrix.smul_apply, one_apply, ones_apply, smul_eq_mul]
    simp only [Option.some.injEq]
    split <;> ring

/-- A column is specified by slope index, intercept and sign column. -/
def frame (f : L → F) : Matrix (F × F) (L × F × Option F) ℝ :=
  .of fun u v => if u.2 = f v.1 * u.1 + v.2.1 then signs F u.1 v.2.2 else 0

private theorem class_dot (h : Fintype.card F % 4 = 3) (f : L → F)
    (i : L) (x y z w : F) :
    (∑ a, ∑ c, frame f (x,y) (i,a,c) * frame f (z,w) (i,a,c)) =
      if (x,y) = (z,w) then Fintype.card F + (1:ℝ) else 0 := by
  have he (a : F) : (∑ c, frame f (x,y) (i,a,c) * frame f (z,w) (i,a,c)) =
      if y = f i * x + a ∧ w = f i * z + a then
        (if x = z then Fintype.card F + (1:ℝ) else 0) else 0 := by
    by_cases hy : y = f i * x + a <;> by_cases hw : w = f i * z + a <;>
      simp [frame, hy, hw, signs_rows h]
  simp_rw [he]
  by_cases h1 : x = z
  · subst z
    by_cases h2 : y = w
    · subst w
      have hh (a : F) : y = f i * x + a ↔ y - f i * x = a := by rw [sub_eq_iff_eq_add']
      simp [hh]
    rw [if_neg (show (x,y) ≠ (x,w) by simp [h2])]
    exact sum_eq_zero fun a _ => if_neg (fun ha => h2 (ha.1.trans ha.2.symm))
  simp [h1]

theorem frame_rows [Fintype L] (h : Fintype.card F % 4 = 3) (f : L → F) :
    frame f * (frame f)ᵀ =
      ((Fintype.card L : ℝ) * (Fintype.card F + 1)) • (1 : Matrix (F × F) (F × F) ℝ) := by
  ext ⟨x,y⟩ ⟨z,w⟩
  simp only [mul_apply, transpose_apply, Fintype.sum_prod_type, class_dot h f, sum_const,
    card_univ, nsmul_eq_mul, Matrix.smul_apply, smul_eq_mul, one_apply]
  split <;> ring

private theorem line_dot (f : L → F) (i j : L) (a b : F) (c e : Option F) :
    ((frame f)ᵀ * frame f) (i,a,c) (j,b,e) =
      ∑ x, if f i * x + a = f j * x + b then signs F x c * signs F x e else 0 := by
  rw [mul_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  simp [frame, ite_mul, mul_ite, eq_comm (a := f j * x + b) (b := f i * x + a)]

theorem frame_diag (h : Fintype.card F % 4 = 3) (f : L → F) (i : L × F × Option F) :
    ((frame f)ᵀ * frame f) i i = Fintype.card F := by
  rcases i with ⟨i,a,c⟩
  simp [line_dot, signs_cols h]

theorem frame_off (h : Fintype.card F % 4 = 3) (f : L → F) (hf : Function.Injective f)
    (u v : L × F × Option F) (huv : u ≠ v) :
    |((frame f)ᵀ * frame f) u v| ≤ 1 := by
  rcases u with ⟨i,a,c⟩
  rcases v with ⟨j,b,e⟩
  rw [line_dot]
  by_cases hij : i = j
  · subst j
    by_cases hab : a = b
    · subst b
      have hce : c ≠ e := by intro he; exact huv (by rw [he])
      simp [signs_cols h, hce]
    simp [hab]
  have hcount : #{x | f i * x + a = f j * x + b} ≤ 1 := by
    rw [card_le_one]
    intro x hx y hy
    have hxy : (f i - f j) * (x - y) = 0 := by
      linear_combination (mem_filter.mp hx).2 - (mem_filter.mp hy).2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hxy).resolve_left (sub_ne_zero.mpr (hf.ne hij)))
  rw [← sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa [abs_mul, signs_abs] using (show
    (#{x | f i * x + a = f j * x + b} : ℝ) ≤ 1 by exact_mod_cast hcount)

end SC.Spectral.Frame
