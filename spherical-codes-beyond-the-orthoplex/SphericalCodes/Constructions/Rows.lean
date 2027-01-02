import Mathlib

/-!
# Real symmetric circulants

We work with a single column. The two norms below use counting
measure. The convolution of columns corresponds to matrix multiplication.
-/

noncomputable section
namespace SC.Constructions
open Matrix

variable {G : Type} [Fintype G]

/-- Euclidean length of a column. -/
def len (f : G → ℝ) : ℝ := ‖(WithLp.toLp 2 f : EuclideanSpace ℝ G)‖

/-- Sum of absolute values. -/
def mass (f : G → ℝ) : ℝ := ∑ i, |f i|

lemma len_sqrt (f : G → ℝ) : len f = Real.sqrt (∑ i, f i ^ 2) := by
  simp [len, EuclideanSpace.norm_eq]

lemma len_sq (f : G → ℝ) : len f ^ 2 = ∑ i, f i ^ 2 := by
  simp [len, EuclideanSpace.norm_sq_eq]

lemma len_sq_dot (f : G → ℝ) : len f ^ 2 = f ⬝ᵥ f := by
  rw [len_sq]
  simp only [dotProduct, sq]

@[simp] lemma len_zero : len (0 : G → ℝ) = 0 := by simp [len]
@[simp] lemma len_pos {f : G → ℝ} : 0 < len f ↔ f ≠ 0 := by simp [len]
lemma len_nn (f : G → ℝ) : 0 ≤ len f := norm_nonneg _
lemma mass_nn (f : G → ℝ) : 0 ≤ mass f := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

lemma len_add (f g : G → ℝ) : len (f+g) ≤ len f + len g := by
  unfold len
  rw [WithLp.toLp_add]
  exact norm_add_le _ _

lemma len_sub (f g : G → ℝ) : len (f-g) ≤ len f + len g := by
  unfold len
  rw [WithLp.toLp_sub]
  exact norm_sub_le _ _

lemma mass_add (f g : G → ℝ) : mass (f+g) ≤ mass f + mass g := by
  simp only [mass, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ ↦ abs_add_le _ _

lemma mass_sub (f g : G → ℝ) : mass (f-g) ≤ mass f + mass g := by
  simp only [mass, Pi.sub_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ ↦ abs_sub _ _

lemma len_smul (c : ℝ) (f : G → ℝ) : len (c • f) = |c| * len f := by
  simp [len, WithLp.toLp_smul, norm_smul]

lemma mass_smul (c : ℝ) (f : G → ℝ) : mass (c • f) = |c| * mass f := by
  simp [mass, abs_mul, Finset.mul_sum]

lemma len_mono {f g : G → ℝ} (h : ∀ i, |f i| ≤ |g i|) : len f ≤ len g := by
  rw [len_sqrt, len_sqrt]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ sq_le_sq.mpr (h i))

lemma len_apply (f : G → ℝ) (i : G) : |f i| ≤ len f := by
  apply le_of_sq_le_sq _ (len_nn f)
  rw [sq_abs, len_sq]
  exact Finset.single_le_sum (f := fun i ↦ f i ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

lemma len_mul_le {f : G → ℝ} {c : ℝ} (h : ∀ i, |f i| ≤ c) (g : G → ℝ) :
    len (f*g) ≤ |c| * len g := by
  rw [← len_smul]
  apply len_mono
  intro i
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right ((h i).trans (le_abs_self _)) (abs_nonneg _)

lemma abs_dot (f g : G → ℝ) : |f ⬝ᵥ g| ≤ len f * len g := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [len_sqrt, len_sqrt]
  simpa only [abs_mul, sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt
    Finset.univ (fun i ↦ |f i|) (fun i ↦ |g i|)

lemma abs_dot_mass (f g : G → ℝ) {c : ℝ} (h : ∀ i, f i ≠ 0 → |g i| ≤ c) :
    |f ⬝ᵥ g| ≤ mass f * c := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [mass, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases he : f i = 0
  · simp [he]
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h i he) (abs_nonneg _)

lemma mass_le_len (f : G → ℝ) : mass f ≤ Real.sqrt (Fintype.card G) * len f := by
  rw [len_sqrt]
  simpa [mass] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun _ : G ↦ (1:ℝ)) (fun i ↦ |f i|)

lemma abs_total (f : G → ℝ) : |∑ i, f i| ≤ mass f := Finset.abs_sum_le_sum_abs _ _

variable [AddCommGroup G]

def sym (f : G → ℝ) : Prop := ∀ i, f (-i) = f i

def cv (f g : G → ℝ) := circulant f *ᵥ g

scoped infixl:74 " ⋆ᵣ " => SC.Constructions.cv

def cubic (f : G → ℝ) := f ⬝ᵥ (f ⋆ᵣ f)

lemma cv_apply (f g : G → ℝ) (i : G) : (f ⋆ᵣ g) i = ∑ j, f (i-j) * g j := rfl

lemma cv_comm (f g : G → ℝ) : f ⋆ᵣ g = g ⋆ᵣ f := by
  rw [← circulant_inj, cv, cv, ← circulant_mul, ← circulant_mul, circulant_mul_comm]

lemma cv_assoc (f g h : G → ℝ) : (f ⋆ᵣ g) ⋆ᵣ h = f ⋆ᵣ (g ⋆ᵣ h) := by
  simp only [cv, ← circulant_mul, mulVec_mulVec]

lemma cv_add (f g h : G → ℝ) : f ⋆ᵣ (g+h) = f ⋆ᵣ g + f ⋆ᵣ h := mulVec_add _ _ _
lemma cv_sub (f g h : G → ℝ) : f ⋆ᵣ (g-h) = f ⋆ᵣ g - f ⋆ᵣ h := mulVec_sub _ _ _

lemma add_cv (f g h : G → ℝ) : (f+g) ⋆ᵣ h = f ⋆ᵣ h + g ⋆ᵣ h := by
  rw [cv_comm, cv_add, cv_comm h f, cv_comm h g]

lemma sub_cv (f g h : G → ℝ) : (f-g) ⋆ᵣ h = f ⋆ᵣ h - g ⋆ᵣ h := by
  rw [cv_comm, cv_sub, cv_comm h f, cv_comm h g]

lemma cv_smul (c : ℝ) (f g : G → ℝ) : f ⋆ᵣ (c • g) = c • (f ⋆ᵣ g) := mulVec_smul _ _ _

lemma smul_cv (c : ℝ) (f g : G → ℝ) : (c • f) ⋆ᵣ g = c • (f ⋆ᵣ g) := by
  rw [cv_comm, cv_smul, cv_comm]

lemma cv_sq_sub (f g : G → ℝ) :
    f ⋆ᵣ f - g ⋆ᵣ g = (f+g) ⋆ᵣ (f-g) := by
  rw [add_cv, cv_sub, cv_sub, cv_comm g f]
  abel

lemma cv_sum (f g : G → ℝ) : ∑ i, (f ⋆ᵣ g) i = (∑ i, f i) * ∑ i, g i := by
  simp only [cv_apply]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul]
  exact congrArg (· * g i) ((Equiv.subRight i).sum_comp f)

lemma sym.cv {f g : G → ℝ} (hf : sym f) (hg : sym g) : sym (f ⋆ᵣ g) := by
  rw [show sym (f ⋆ᵣ g) ↔ (circulant (f ⋆ᵣ g)).IsSymm from circulant_isSymm_iff.symm,
    SC.Constructions.cv, ← circulant_mul, IsSymm, transpose_mul, (circulant_isSymm_iff.mpr hf).eq,
    (circulant_isSymm_iff.mpr hg).eq, circulant_mul_comm]

omit [Fintype G] in
lemma sym.add {f g : G → ℝ} (hf : sym f) (hg : sym g) : sym (f+g) := by
  intro i
  simp [hf i, hg i]

omit [Fintype G] in
lemma sym.sub {f g : G → ℝ} (hf : sym f) (hg : sym g) : sym (f-g) := by
  intro i
  simp [hf i, hg i]

omit [Fintype G] in
lemma sym.smul {f : G → ℝ} (hf : sym f) (c : ℝ) : sym (c • f) := by
  intro i
  simp [hf i]

omit [Fintype G] in
lemma sym.mul {f g : G → ℝ} (hf : sym f) (hg : sym g) : sym (f*g) := by
  intro i
  simp [hf i, hg i]

lemma sym.dot_cv {f : G → ℝ} (hf : sym f) (g h : G → ℝ) :
    g ⬝ᵥ (f ⋆ᵣ h) = (f ⋆ᵣ g) ⬝ᵥ h := by
  rw [SC.Constructions.cv, dotProduct_mulVec, ← mulVec_transpose, (circulant_isSymm_iff.mpr hf).eq]
  rfl

lemma sym.cv_zero {f : G → ℝ} (hf : sym f) (g : G → ℝ) : (f ⋆ᵣ g) 0 = f ⬝ᵥ g := by
  simp only [cv_apply, zero_sub, hf _, dotProduct]

omit [AddCommGroup G] in
lemma len_perm (f : G → ℝ) (e : G ≃ G) : len (fun x ↦ f (e x)) = len f := by
  rw [len_sqrt, len_sqrt, e.sum_comp (fun x ↦ f x ^ 2)]

lemma cv_abs (f g : G → ℝ) (i : G) : |(f ⋆ᵣ g) i| ≤ len f * len g := by
  rw [← len_perm f (Equiv.subLeft i)]
  exact abs_dot (fun j ↦ f (i-j)) g

lemma cv_abs_mass {f : G → ℝ} {c : ℝ} (h : ∀ x, |f x| ≤ c) (g : G → ℝ) (i : G) :
    |(f ⋆ᵣ g) i| ≤ c * mass g := by
  rw [cv_apply, mass, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h _) (abs_nonneg _)

lemma len_cv_mass (f g : G → ℝ) : len (f ⋆ᵣ g) ≤ len f * mass g := by
  have he : (WithLp.toLp 2 (f ⋆ᵣ g) : EuclideanSpace ℝ G) =
      ∑ j, g j • (WithLp.toLp 2 (fun i ↦ f (i-j)) : EuclideanSpace ℝ G) := by
    ext i
    simp [cv_apply, mul_comm]
  rw [len, he]
  refine (norm_sum_le _ _).trans ?_
  rw [mass, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact le_of_eq (congrArg (· * |g j|) (len_perm f (Equiv.subRight j)))

lemma len_cv (f g : G → ℝ) : len (f ⋆ᵣ g) ≤ len f * (Real.sqrt (Fintype.card G) * len g) :=
  (len_cv_mass f g).trans (mul_le_mul_of_nonneg_left (mass_le_len g) (len_nn f))

lemma sym.len_cv_sq {f : G → ℝ} (hf : sym f) (g : G → ℝ) :
    len (f ⋆ᵣ g) ^ 2 ≤ mass (f ⋆ᵣ f) * len g ^ 2 := by
  have he : len (f ⋆ᵣ g) ^ 2 = g ⬝ᵥ ((f ⋆ᵣ f) ⋆ᵣ g) := by
    rw [len_sq_dot, cv_assoc, hf.dot_cv g]
  rw [he, cv_comm]
  have h := (le_abs_self _).trans (abs_dot g (g ⋆ᵣ (f ⋆ᵣ f)))
  exact h.trans ((mul_le_mul_of_nonneg_left (len_cv_mass _ _) (len_nn _)).trans_eq (by ring))

end SC.Constructions
