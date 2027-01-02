import GraphSphericity.Midpoint.Partition
import GraphSphericity.Midpoint.Scaling

/-! # Halving a quadratic-form upper bound by a weighted cut

For every r above the original bound t, the inverse of r I − P produces
positive weights. A minimizing partition bounds both principal blocks by
r/2. There are finitely many partitions, so one works at t/2.
-/

noncomputable section
namespace GS.Midpoint
open Matrix Finset Filter
open scoped Topology

variable {ι : Type} [Fintype ι] {t r : ℝ}

private theorem weight (P : Matrix ι ι ℝ) (h₀ : ∀ i j, 0 ≤ P i j)
    (ht : ∀ a : ι → ℝ, a ⬝ᵥ P.mulVec a ≤ t * (a ⬝ᵥ a)) (hr : t < r) :
    ∃ z : ι → ℝ, (∀ i, 0 < z i) ∧ ∀ i, ∑ j, P i j * z j ≤ r * z i := by
  classical
  let A := r • (1 : Matrix ι ι ℝ) - P
  have ha (v : ι → ℝ) : (r-t) * (∑ i, v i^2) ≤ v ⬝ᵥ A.mulVec v := by
    rw [show A = _ from rfl,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
      smul_eq_mul,sub_mul,show (∑ i, v i^2) = v ⬝ᵥ v by simp [dotProduct,sq]]
    exact sub_le_sub_left (ht v) _
  have hb (i j) (hij : i ≠ j) : A i j ≤ 0 := by simp [A,one_apply,hij,h₀]
  obtain ⟨z,hz,hn⟩ := Scaling.solve (sub_pos.mpr hr) ha hb (fun _ => 1) (fun _ => zero_le_one)
  rw [show A = _ from rfl,sub_mulVec,smul_mulVec,one_mulVec] at hz
  have he (i) : r * z i - ∑ j, P i j * z j = 1 := congrFun hz i
  refine ⟨z,fun i => (hn i).lt_of_ne ?_,fun i => by linarith only [he i]⟩
  intro h
  have hi := he i
  rw [← h,mul_zero] at hi
  linarith only [hi,sum_nonneg (s := univ) (fun j _ => mul_nonneg (h₀ i j) (hn j))]

private theorem above (P : Matrix ι ι ℝ) (hP : P.IsHermitian)
    (h₀ : ∀ i j, 0 ≤ P i j) (hdiag : ∀ i, P i i = 0)
    (ht : ∀ a : ι → ℝ, a ⬝ᵥ P.mulVec a ≤ t * (a ⬝ᵥ a)) (hr : t < r) :
    ∃ f : ι → Bool, ∀ b : Bool, ∀ a : {i // f i = b} → ℝ,
      a ⬝ᵥ (P.submatrix Subtype.val Subtype.val).mulVec a ≤ r/2 * (a ⬝ᵥ a) := by
  obtain ⟨z,hz,he⟩ := weight P h₀ ht hr
  have hs (i j) : P i j = P j i := (isHermitian_iff_isSymm.mp hP).apply j i
  let w := fun i j => P i j * z j * z i
  obtain ⟨f,hf⟩ := Partition.halve w
    (fun i j => by unfold w; rw [hs i j]; ring) (by simp [w,hdiag])
  refine ⟨f,fun b a => ?_⟩
  let u : {i // f i = b} → ι := Subtype.val
  have hb (i : {i // f i = b}) : ∑ j, P (u i) (u j) * z (u j) ≤ r/2 * z (u i) := by
    have h := hf b i
    simp only [w, ← sum_mul] at h
    apply le_of_mul_le_mul_right _ (hz (u i))
    linarith only [h,mul_le_mul_of_nonneg_right (he (u i)) (hz (u i)).le]
  have h := Scaling.scaled (fun i j => h₀ (u i) (u j)) (fun i j => hs (u i) (u j))
    (z ∘ u) (fun i => hz _) hb a
  simpa only [dotProduct,mulVec,submatrix_apply,mul_sum,sq,mul_left_comm,mul_assoc] using h

/-- One partition simultaneously halves the bound on both principal blocks. -/
theorem two_sided_cut (P : Matrix ι ι ℝ) (hP : P.IsHermitian) (h₀ : ∀ i j, 0 ≤ P i j)
    (hdiag : ∀ i, P i i = 0) (ht : ∀ a : ι → ℝ, a ⬝ᵥ P.mulVec a ≤ t * (a ⬝ᵥ a)) :
    ∃ f : ι → Bool, ∀ b : Bool, ∀ a : {i // f i = b} → ℝ,
      a ⬝ᵥ (P.submatrix Subtype.val Subtype.val).mulVec a ≤ t/2 * (a ⬝ᵥ a) := by
  classical
  by_contra! hbad
  have h : ∀ᶠ r in 𝓝[>] t, ∀ f : ι → Bool, ∃ b : Bool, ∃ a : {i // f i = b} → ℝ,
      r/2 * (a ⬝ᵥ a) < a ⬝ᵥ (P.submatrix Subtype.val Subtype.val).mulVec a := by
    rw [eventually_all]
    intro f
    obtain ⟨b,a,ha⟩ := hbad f
    have hc : Continuous (fun r : ℝ => r/2 * (a ⬝ᵥ a)) := by fun_prop
    exact ((hc.continuousWithinAt.tendsto).eventually_lt_const ha).mono fun _ h => ⟨b,a,h⟩
  obtain ⟨r,h,hr⟩ := (h.and self_mem_nhdsWithin).exists
  obtain ⟨f,hf⟩ := above P hP h₀ hdiag ht (show t < r from hr)
  obtain ⟨b,a,ha⟩ := h f
  exact ha.not_ge (hf b a)

/-- A principal submatrix inherits a quadratic-form upper bound. -/
lemma restrict_bound {κ : Type} [Fintype κ] {P : Matrix ι ι ℝ} (hP : P.IsHermitian)
    (ht : ∀ a : ι → ℝ, a ⬝ᵥ P.mulVec a ≤ t * (a ⬝ᵥ a)) (u : κ ↪ ι) (a : κ → ℝ) :
    a ⬝ᵥ (P.submatrix u u).mulVec a ≤ t * (a ⬝ᵥ a) := by
  classical
  have hn : (t • (1 : Matrix ι ι ℝ) - P).PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v => ?_⟩
    · simp [IsHermitian,(isHermitian_iff_isSymm.mp hP).eq]
    simp only [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,
      dotProduct_smul,smul_eq_mul]
    exact sub_nonneg.mpr (ht v)
  have hu := hn.submatrix u
  simp only [submatrix_sub,submatrix_smul,Pi.sub_apply,Pi.smul_apply,submatrix_one u u.injective] at hu
  simpa only [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,
    dotProduct_smul,smul_eq_mul,sub_nonneg] using hu.dotProduct_mulVec_nonneg a

/-- Keep exactly half the labels, rounded up, from the larger side. -/
theorem cut (P : Matrix ι ι ℝ) (hP : P.IsHermitian) (h₀ : ∀ i j, 0 ≤ P i j)
    (hdiag : ∀ i, P i i = 0) (ht : ∀ a : ι → ℝ, a ⬝ᵥ P.mulVec a ≤ t * (a ⬝ᵥ a)) :
    ∃ u : Fin ((Fintype.card ι+1)/2) → ι, Function.Injective u ∧
      ∀ a : Fin ((Fintype.card ι+1)/2) → ℝ, a ⬝ᵥ (P.submatrix u u).mulVec a ≤ t/2 * (a ⬝ᵥ a) := by
  obtain ⟨f,hf⟩ := two_sided_cut P hP h₀ hdiag ht
  obtain ⟨b,⟨u⟩⟩ := Partition.larger (le_refl _) f
  exact ⟨Subtype.val ∘ u,Subtype.val_injective.comp u.injective,
    restrict_bound (hP.submatrix Subtype.val) (hf b) u⟩

end GS.Midpoint
