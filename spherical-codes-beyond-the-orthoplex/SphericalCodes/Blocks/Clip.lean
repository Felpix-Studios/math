import SphericalCodes.Blocks.Caps

/-! # Entrywise clipping of the center Gram -/

noncomputable section
namespace SC.Blocks
open EndStatement Finset Matrix Spectral Real
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] {N : ℕ} {s L δ η : ℝ}

def clip (s x : ℝ) := max (-s) (min s x)

lemma clip_le (hs : 0 ≤ s) (x : ℝ) : |clip s x| ≤ s := by
  rw [abs_le,clip]
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

lemma clip_error {x y : ℝ} (hs : 0 ≤ s) (hy : 0 ≤ y) (hx : |x| ≤ s+y) :
    |x-clip s x| ≤ y := by
  obtain ⟨h1,h2⟩ := abs_le.mp hx
  unfold clip
  rw [abs_le]
  rcases le_total x s with h|h
  · rw [min_eq_right h]
    rcases le_total x (-s) with hh|hh
    · rw [max_eq_left hh]
      constructor <;> linarith
    · rw [max_eq_right hh]
      constructor <;> linarith
  · rw [min_eq_left h,max_eq_right (by linarith : -s ≤ s)]
    constructor <;> linarith

private lemma scalar_prod {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    a*b ≤ t^2 + a*max (b-t) 0 + b*max (a-t) 0 := by
  rcases le_total a t with h|h
  · have h1 := mul_le_mul_of_nonneg_left (le_max_left (b-t) 0) ha
    linarith only [h1,mul_le_mul_of_nonneg_right h ht,mul_nonneg hb (le_max_right (a-t) 0)]
  rcases le_total b t with hh|hh
  · have h1 := mul_le_mul_of_nonneg_left (le_max_left (a-t) 0) hb
    linarith only [h1,mul_le_mul_of_nonneg_right hh ht,mul_nonneg ha (le_max_right (b-t) 0)]
  linarith only [mul_le_mul_of_nonneg_left (le_max_left (b-t) 0) ha,
    mul_le_mul_of_nonneg_left (le_max_left (a-t) 0) hb,mul_nonneg
      (sub_nonneg.mpr h) (sub_nonneg.mpr hh)]

def clipped (s : ℝ) (K : Matrix ι ι ℝ) : Matrix ι ι ℝ := Matrix.of fun i j => clip s (K i j)

omit [Fintype ι] in
@[simp] lemma clipped_apply (s : ℝ) (K : Matrix ι ι ℝ) (i j : ι) :
    clipped s K i j = clip s (K i j) := rfl

private lemma residual_le (hs : 0 ≤ s) (K : Matrix ι ι ℝ) (v : ι → Space N) :
    frobSq (K-clipped s K) ≤ 3*frobSq (K-gram ℝ v) +
      6*(∑ i, ‖v i‖^2)*(∑ i, max (‖v i‖-√s) 0 ^ 2) := by
  let a := fun i => max (‖v i‖-√s) 0
  have h (i j : ι) : (K i j-clip s (K i j))^2 ≤
      3*(K i j-⟪v i,v j⟫)^2 + 3*‖v i‖^2*(a j)^2 + 3*(a i)^2*‖v j‖^2 := by
    have h0 := scalar_prod (norm_nonneg (v i)) (norm_nonneg (v j)) (sqrt_nonneg s)
    rw [sq_sqrt hs] at h0
    have hi : 0 ≤ a i := le_max_right _ _
    have hj : 0 ≤ a j := le_max_right _ _
    have h1 : |K i j| ≤ s + (|K i j-⟪v i,v j⟫| + ‖v i‖*a j + a i*‖v j‖) := by
      unfold a
      linarith only [h0, abs_sub_abs_le_abs_sub (K i j) ⟪v i,v j⟫,
        abs_real_inner_le_norm (v i) (v j)]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (clip_error hs (by positivity) h1) 2
    rw [sq_abs] at h2
    have h3 (x y z : ℝ) : (x+y+z)^2 ≤ 3*x^2 + 3*y^2 + 3*z^2 := by
      nlinarith only [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]
    apply h2.trans
    apply (h3 _ _ _).trans
    rw [sq_abs]
    exact le_of_eq (by ring)
  have h1 := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => h i j
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at h1
  simp only [frobSq, Matrix.sub_apply,gram_apply,clipped_apply]
  unfold a at h1
  linarith only [h1]

omit [Fintype ι] in
lemma subset_nonneg {K : Matrix ι ι ℝ} (hK : K.PosSemidef) (S : Finset ι) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, K i j := by
  classical
  have h := (hK.submatrix (fun i : S => i.val)).dotProduct_mulVec_nonneg (fun _ => 1)
  simp only [dotProduct,mulVec,Pi.star_apply,star_trivial,mul_one,one_mul,submatrix_apply] at h
  rw [← Finset.sum_coe_sort S (fun i => ∑ j ∈ S, K i j)]
  simpa only [Finset.sum_coe_sort] using h

omit [Fintype ι] in
lemma gram_sum {d : ℕ} (v : ι → Space d) (S : Finset ι) :
    ∑ i ∈ S, ∑ j ∈ S, gram ℝ v i j = ‖∑ i ∈ S, v i‖^2 := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  simp only [inner_sum,gram_apply]

/-- The error bound depends on the trace, cutoff, and largest diagonal
entry. It is independent of the matrix size. -/
theorem clip_center (hL : 0 < L) (he : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type} [Fintype ι] {K : Matrix ι ι ℝ} {s δ : ℝ},
      0 ≤ s → K.PosSemidef → K.trace ≤ L → (∀ i, K i i ≤ δ) →
      (∀ S : Finset ι, (∑ i ∈ S, ∑ j ∈ S, K i j) ≤ L + S.card^2*s) →
      frobSq (K-clipped s K) ≤ 3*η*L + 12*η^2*L^2 + C*√δ := by
  obtain ⟨C,hC,hcap⟩ := length_sum ⌈L/η⌉₊ he
  refine ⟨6*L*C*√L,by positivity,?_⟩
  intro ι _ K s δ hs hK ht hd hS
  obtain ⟨v,hv,hv'⟩ := compress he hK ht
  have hdiag (i) : ‖v i‖^2 ≤ K i i := by
    have h1 : 0 ≤ (K-gram ℝ v) i i := hv.diag_nonneg
    rw [Matrix.sub_apply,gram_apply,real_inner_self_eq_norm_sq] at h1
    exact sub_nonneg.mp h1
  have hsum : ∑ i, ‖v i‖^2 ≤ L := (sum_le_sum fun i _ => hdiag i).trans ht
  have hsub (S : Finset ι) : ‖∑ i ∈ S, v i‖^2 ≤ L + S.card^2*s := by
    have h1 := subset_nonneg hv S
    simp only [Matrix.sub_apply,sum_sub_distrib,gram_sum] at h1
    exact (sub_nonneg.mp h1).trans (hS S)
  have h0 := hcap v hs hL.le (fun i => (hdiag i).trans (hd i)) hsum hsub
  have h1 := mul_le_mul hsum h0 (sum_nonneg fun _ _ => sq_nonneg _) hL.le
  linarith only [h1,residual_le hs K v,hv']

end SC.Blocks
